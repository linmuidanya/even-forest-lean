import EvenForest.Basic

namespace EvenForest

open Classical
noncomputable section
variable {n m : Nat}

/- §§1–4 and Appendix A. Graphs are simple spanning edge predicates.
   A second argument S restricts the vertex universe, including isolated vertices. -/
abbrev VSet (n : Nat) := Fin n → Prop
abbrev Graph (n : Nat) := Edge n → Prop
abbrev WalkList (n : Nat) := List (Fin n)

def allV (n : Nat) : VSet n := fun _ => True
def verts (p : WalkList n) : VSet n := fun v => v ∈ p
def inside (S T : VSet n) := ∀ x, S x → T x
def apart (S T : VSet n) := ∀ x, S x → ¬ T x
def unionV (S T : VSet n) : VSet n := fun v => S v ∨ T v
def diffV (S T : VSet n) : VSet n := fun v => S v ∧ ¬ T v
def outside (S : VSet n) : VSet n := fun v => ¬ S v
def without (S : VSet n) (x : Fin n) : VSet n := fun v => S v ∧ v ≠ x
def card (S : VSet n) := ((List.finRange n).filter fun v => decide (S v)).length
def endsIn (S : VSet n) (e : Edge n) := S e.val.1 ∧ S e.val.2
def meets (S : VSet n) (e : Edge n) := S e.val.1 ∨ S e.val.2
def incident (e : Edge n) (v : Fin n) := v = e.val.1 ∨ v = e.val.2
def complete (n : Nat) : Graph n := fun _ => True
def induced (G : Graph n) (S : VSet n) : Graph n := fun e => G e ∧ endsIn S e
def subgraph (G H : Graph n) := ∀ e, G e → H e
def adj (G : Graph n) (x y : Fin n) := ∃ e ∈ edgeBetween x y, G e
def edges (G : Graph n) := (completeEdges n).filter fun e => decide (G e)
def size (G : Graph n) := (edges G).length
def countIn (G : Graph n) (S : VSet n) := size (induced G S)
def missing (G : Graph n) (S : VSet n) := chooseTwo (card S) - countIn G S
def neighbors (G : Graph n) (v : Fin n) : VSet n := adj G v
def deg (G : Graph n) (v : Fin n) := card (neighbors G v)
def degreeIn (G : Graph n) (S : VSet n) (v : Fin n) := deg (induced G S) v
def minDeg (G : Graph n) := ((List.finRange n).map (deg G)).foldl min n
def common (G : Graph n) (x y : Fin n) := card (n := n) (fun z => adj G x z ∧ adj G y z)
def clique (G : Graph n) (S : VSet n) := ∀ e, endsIn S e → G e
def independent (G : Graph n) (S : VSet n) := ∀ e, endsIn S e → ¬ G e
def bipart (G : Graph n) (X Y : VSet n) : Graph n :=
  fun e => G e ∧ ((X e.val.1 ∧ Y e.val.2) ∨ (Y e.val.1 ∧ X e.val.2))
def nearBipartite (G : Graph n) (S : VSet n) (a b d : Nat) :=
  ∃ X Y, inside X S ∧ inside Y S ∧ apart X Y ∧ card X = a ∧ card Y = b ∧
    a*b ≤ size (bipart G X Y) + d

def onEdges (es : List (Edge n)) : Graph n := fun e => e ∈ es
def pathGraph (p : WalkList n) := onEdges (pathEdges p)
def cycleGraph (p : WalkList n) := pathGraph (p ++ p.take 1)
def pathOn (G : Graph n) (S : VSet n) (p : WalkList n) :=
  p ≠ [] ∧ p.Nodup ∧ inside (verts p) S ∧ subgraph (pathGraph p) G
def cycleOn (G : Graph n) (S : VSet n) (p : WalkList n) :=
  3 ≤ p.length ∧ p.Nodup ∧ inside (verts p) S ∧ subgraph (cycleGraph p) G
def hasPath (G : Graph n) (S : VSet n) (k : Nat) :=
  ∃ p, pathOn G S p ∧ p.length = k
def hasCycle (G : Graph n) (S : VSet n) (k : Nat) :=
  ∃ p, cycleOn G S p ∧ p.length = k
def longest (G : Graph n) (S : VSet n) (p : WalkList n) :=
  pathOn G S p ∧ ∀ q, pathOn G S q → q.length ≤ p.length
def longestCycle (G : Graph n) (S : VSet n) (p : WalkList n) :=
  cycleOn G S p ∧ ∀ q, cycleOn G S q → q.length ≤ p.length
def circBelow (G : Graph n) (S : VSet n) (k : Nat) :=
  ∀ p, cycleOn G S p → p.length < k
def forest (G : Graph n) := circBelow G (allV n) 3
def endpoint (p : WalkList n) (x : Fin n) := p.head? = some x ∨ p.getLast? = some x
/-- The manuscript numbers path vertices from 1. -/
def atPos (p : WalkList n) (i : Nat) (x : Fin n) := 0 < i ∧ p[i-1]? = some x
def alternate (p : WalkList n) (r : Nat) : VSet n :=
  fun x => ∃ i, atPos p i x ∧ r < i ∧ i + r ≤ p.length ∧ (i-r)%2 = 1

def connected (G : Graph n) (S : VSet n) :=
  (∃ x, S x) ∧ ∀ x y, S x → S y →
    ∃ p, pathOn G S p ∧ p.head? = some x ∧ p.getLast? = some y
def component (G : Graph n) (S B : VSet n) :=
  inside B S ∧ connected G B ∧ ∀ x y, B x → S y → adj G x y → B y
def twoConnected (G : Graph n) (S : VSet n) :=
  3 ≤ card S ∧ connected G S ∧ ∀ x, S x → connected G (without S x)
def block (G : Graph n) (S B : VSet n) :=
  inside B S ∧ twoConnected G B ∧
    ∀ T, inside B T → inside T S → twoConnected G T → inside T B
def bridge (G : Graph n) (e : Edge n) :=
  G e ∧ ¬ ∃ p, pathOn (fun f => G f ∧ f ≠ e) (allV n) p ∧
    p.head? = some e.val.1 ∧ p.getLast? = some e.val.2
def isBlock (G : Graph n) (B : VSet n) :=
  block G (allV n) B ∨ ∃ e, bridge G e ∧ B = incident e

/- Host colors and representative edges are different objects. -/
def colors (c : Coloring n) (G : Graph n) := ((edges G).map c).eraseDups
def rainbow (c : Coloring n) (G : Graph n) := ((edges G).map c).Nodup
def rep (c : Coloring n) (G : Graph n) :=
  rainbow c G ∧ ∀ e, ∃ f, G f ∧ c f = c e
def everyMin (c : Coloring n) (d : Nat) := ∀ G, rep c G → d ≤ minDeg G
def connectedRep (c : Coloring n) := ∃ G, rep c G ∧ connected G (allV n)
def avoids (c : Coloring n) (F : List Nat) := ¬ HasRainbowCopy c F
def hostColor (c : Coloring n) (x y : Fin n) (i : Nat) :=
  ∃ e ∈ edgeBetween x y, c e = i
def lose (c : Coloring n) (x : Fin n) :=
  UsesColors c - (colors c (induced (complete n) (without (allV n) x))).length
def discard (c : Coloring n) (G : Graph n) (I : List Nat) : Graph n :=
  fun e => G e ∧ c e ∉ I
def swapIn (c : Coloring n) (G : Graph n) (e : Edge n) : Graph n :=
  fun f => f = e ∨ (G f ∧ c f ≠ c e)
def rainbowCycle (c : Coloring n) (k : Nat) :=
  ∃ p, cycleOn (complete n) (allV n) p ∧ p.length = k ∧ rainbow c (cycleGraph p)
def maxUpTo (N : Nat) (P : Nat → Prop) :=
  (List.range (N+1)).foldl (fun a b => if P b then max a b else a) 0
def cycleAR (n k : Nat) :=
  maxUpTo (n*n) fun q => ∃ c : Coloring n, UsesColors c = q ∧ ¬ rainbowCycle c k
def exPath (n k : Nat) :=
  maxUpTo (n*n) fun q => ∃ G : Graph n, size G = q ∧ ¬ hasPath G (allV n) k

/- §3.1 and Appendix A. H is specified up to relabeling. -/
def h (N k z : Nat) := chooseTwo (k-z) + z*(N+z-k)
def kopylovGraph (A B : VSet n) : Graph n := fun e => endsIn B e ∨ meets A e
def inH (G : Graph n) (S : VSet n) (k z : Nat) :=
  ∃ A B, inside A B ∧ inside B S ∧ card A = z ∧ card B = k-z ∧
    subgraph (induced G S) (kopylovGraph A B)
def stability (N k : Nat) := max (h N k 3) (h N k ((k-1)/2-1))
/-- Identify y with x. Use the surviving vertex set S minus y. -/
def contract (G : Graph n) (x y : Fin n) : Graph n :=
  fun e => ¬ incident e y ∧ (G e ∨ (e.val.1 = x ∧ adj G y e.val.2) ∨
    (e.val.2 = x ∧ adj G e.val.1 y))
def cone (G : Graph n) : Graph (n+1) :=
  fun e => incident e (Fin.last n) ∨
    ∃ x y : Fin n, e.val.1 = x.castSucc ∧ e.val.2 = y.castSucc ∧ adj G x y

end
end EvenForest
