"""Build the upstream Lean blueprint and link its declarations to this repository."""
import argparse
import re
import subprocess
from pathlib import Path
from shutil import copyfile

ROOT = Path(__file__).resolve().parents[2]
SRC = ROOT / "blueprint/src"
WEB = ROOT / "blueprint/web"
GITHUB = "https://github.com/linmuidanya/even-forest-lean"
GRAPH = "dep_graph_document.html"

# Use the imported constants themselves. No dependency on doc-gen4 or Mathlib.
EXTRACT = """import EvenForest
open Lean

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`EvenForest).isPrefixOf mod then
      for info in data.constants do
        let deps := info.getUsedConstantsAsSet.toList.map Name.toString
        IO.println (String.intercalate " " (info.name.toString :: deps))
"""

def require(test, message):
    if not test:
        raise ValueError(message)


def read_blueprint():
    tex = (SRC / "web.tex").read_text()
    nodes, uses = {}, {}
    blocks = re.split(r"\\label\{(\w+)\}", tex)
    for name, body in zip(blocks[1::2], blocks[2::2]):
        refs = re.findall(r"\\lean\{([^}]+)\}", body)
        if not refs:  # section heading
            continue
        require(name not in nodes and len(refs) == 1, name)
        nodes[name] = set(refs[0].split(","))
        uses[name] = {dep for row in re.findall(r"\\uses\{([^}]+)\}", body)
                      for dep in row.split(",")}
    declarations = set((ROOT / "blueprint/lean_decls").read_text().splitlines())
    require(declarations and set.union(*nodes.values()) == declarations,
            "leanblueprint and the source disagree on declarations")
    return nodes, uses, declarations


def audit(nodes, uses, declarations):
    subprocess.run(["lake", "build"], cwd=ROOT, check=True)
    subprocess.run(["lake", "env", "lean", "Check.lean"], cwd=ROOT, check=True)
    output = subprocess.run(["lake", "env", "lean", "--stdin"], cwd=ROOT,
                            input=EXTRACT, text=True, check=True, stdout=subprocess.PIPE)
    adj = {name: set(deps) for name, *deps in
           (line.split() for line in output.stdout.splitlines() if line.strip())}
    require(declarations <= adj.keys(), f"Unknown Lean names: {declarations - adj.keys()}")

    # An arrow between groups requires a real path between their Lean constants.
    # Follow dependencies in types and proof terms, including private helpers.
    for name, targets in nodes.items():
        seen, todo = set(), list(targets)
        while todo:
            key = todo.pop()
            if key not in seen:
                seen.add(key)
                todo.extend(adj.get(key, ()))
        for dep in uses[name]:
            require(nodes[dep] & (seen - targets), f"Unsupported dependency: {dep} -> {name}")
        if name == "Comparison":
            for extra in ("Matching", "Cycles", "Suzuki"):
                require(not nodes[extra] & seen, f"Review the role of {extra}")
    print(f"Checked {len(declarations)} Lean declarations and {sum(map(len, uses.values()))} dependencies.")


def source_urls(declarations):
    rev = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
    urls = {}
    for path in sorted((ROOT / "EvenForest").rglob("*.lean")):
        for line, text in enumerate(path.read_text().splitlines(), 1):
            decl = re.match(r"^(?:noncomputable )?(?:def|abbrev|theorem) (\w+)\b", text)
            if decl and (name := "EvenForest." + decl[1]) in declarations:
                require(name not in urls, f"Ambiguous source for {name}")
                urls[name] = f"{GITHUB}/blob/{rev}/{path.relative_to(ROOT)}#L{line}"
    require(declarations == urls.keys(), f"Missing source: {declarations - urls.keys()}")
    return urls


def publish(nodes, uses, urls):
    # leanblueprint normally links to a doc-gen4 server. This project has no
    # doc-gen4 dependency. Keep the upstream graph and target GitHub lines directly.
    copyfile(SRC / "reader.css", WEB / "reader.css")
    for page in ("index.html", GRAPH):
        path = WEB / page
        html = path.read_text()
        for decl, url in urls.items():
            old = f"{GITHUB}/find/#doc/{decl}\""
            require(old in html, f"Missing {decl} in {page}")
            html = html.replace(old, url + '"')
        require("/find/#doc/" not in html, f"Unresolved links in {page}")
        html = html.replace("mathjax@3/", "mathjax@3.2.2/")
        html = html.replace("</head>", '<link rel="stylesheet" href="reader.css">\n</head>')
        if page == GRAPH:
            graph = html.split(".renderDot(")[1].split(")\n")[0]
            labels = set(re.findall(r"(\w+)\s+\[color=green,", graph))
            require(labels == nodes.keys() and graph.count("fillcolor=") == len(nodes),
                    "Check all graph nodes and proof markers")
            edges = re.findall(r"(\w+) -> (\w+)", graph)
            require(all(src in uses[dst] for src, dst in edges), "Unexpected graph edges")
            for name, deps in uses.items():
                seen, todo = set(), [name]
                while todo:
                    key = todo.pop()
                    if key not in seen:
                        seen.add(key)
                        todo.extend(a for a, b in edges if b == key)
                require(deps <= seen, f"Missing incoming dependencies for {name}")
            print(f"Rendered {len(labels)} nodes and {len(edges)} arrows after transitive reduction.")
        else:
            navigation = f'''<nav class="links" aria-label="Blueprint">
<a href="{GRAPH}">Dependency graph</a>
<a href="#edge">With an isolated edge</a>
<a href="#pair">Without one</a>
<a href="#matching">Matching</a>
<a href="#inputs">Inputs</a>
<a href="#independent">Independent results</a>
<a href="{GITHUB}">GitHub</a>
</nav>'''
            html = html.replace('<h1 id="statement">', navigation + '<h1 id="statement">')
            for name, decls in nodes.items():
                links = " ".join(f'<a href="{urls[x]}">{x.split(".")[-1]}</a>'
                                 for x in sorted(decls))
                refs = " ".join(f'<a href="#{x}">{x}</a>' for x in sorted(uses[name]))
                before, rest = html.split(f'id="{name}">', 1)
                anchor = '<div class="thm_header_extras">'
                heading, tail = rest.split(anchor, 1)
                extra = f'<div class="sources">Lean {links}</div>'
                if refs:
                    extra += f'<div class="dependencies">Uses {refs}</div>'
                # Put direct links after the statement, also on touch screens.
                end = tail.index("\n  </div>\n</div>\n", tail.index('_thmcontent">')) + len("\n  </div>")
                tail = tail[:end] + "\n" + extra + tail[end:]
                html = before + f'id="{name}">' + heading + anchor + tail
            require(html.count('class="sources"') == len(nodes) and navigation in html,
                    "Missing reader navigation")
            html = html.replace('class="proof_caption">\n    Proof', 'class="proof_caption">\n    Proof sketch')
        path.write_text(html)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--web-only", action="store_true", help="Render without running Lean")
    args = parser.parse_args()
    subprocess.run(["leanblueprint", "web"], cwd=ROOT, check=True)
    nodes, uses, decls = read_blueprint()
    if not args.web_only:
        audit(nodes, uses, decls)
    publish(nodes, uses, source_urls(decls))
