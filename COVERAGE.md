# Manuscript coverage

The reference is the 39-page **Disjoint-Even-Order-Paths.tex**, saved version 4 (2026-12-16),
titled *Anti-Ramsey Numbers of Disjoint Even-Order Paths*. The saved release and readback
TeX files agree. SHA-256 is `aed9603132a9f00110f06a85278977e4da818e6952430facf968bc0415e775a4`.
The corresponding 39-page PDF readback has SHA-256
`64b9c45732ab9d178e0b0059137d5c66899c722bdab20bc01162b28c0d7bf309`.
The older 22-page EJC v7 and arXiv v5 have different outlines. All numbering and line
ranges below use v4. No submission portal files were checked.

## How to read the map

The **199 original statements** have 55 checked, 49 dependent, 77 open internal, 18 external.
Across **364 named theorems** including helpers there are 218 checked, 51 dependent, 77 open internal, 18 external.
The 95 admissions remain explicit. Every definition is free of admissions.

* **C** denotes a checked proof. Its transitive axiom list excludes `sorryAx`.
* **D** denotes a Lean proof term that still reaches an admission.
* **O** denotes an open internal proof with body `by sorry`.
* **E** denotes a cited input with body `by sorry`.

The last column describes the manuscript argument. The compiled proof can currently
end at an open intermediate statement before reaching all intended inputs. See the
[dependency audit](#dependency-audit) below. The manuscript entries retain their
original grouping even where definitions or proofs moved to supporting modules.
All 199 original theorem signatures and the existing definitions' types were
compared through `import EvenForest`, including implicit argument order.

References to earlier work used only for context (XY, GW, general odd paths) supply no
premises. The partition formula is the graphic/color specialization of Edmonds. For
[FKLV](https://arxiv.org/pdf/1704.02866), only the odd-k forms of Theorem 2.3 and
Lemmas 3.1 and 4.6 are needed.

* [Basic](EvenForest/Basic.lean) retains the scaffold's definitions. A path order is its
  vertex count. Components are ordered for witnesses and may be permuted for grouping.
  The empty feasible set has maximum zero, including the single-edge convention at m = 1.
* [Graph](EvenForest/Graph.lean) works on the original undirected edges. Vertex sets
  specify induced domains, so a singleton is visible even with no edges. A representative
  is spanning and uses each host color exactly once. Host pairs are tested independently
  of representative adjacency. Contraction keeps the first endpoint and removes the second.
* §3 uses `pairStart` for (1.4). §4 uses `firstLinear`, where the spanning matching
  exception matters. Appendix A uses `pathStart`, including the separate host 6.
  Differences with possible negative signs use integers, positive parts use natural
  subtraction and half-integer thresholds use doubled comparisons.
* The order a ≥ b in lines 995–997 is swapped as specified in line 1092 before the cycle
  analysis. Lemmas 3.2–3.3 retain the avoiding coloring and exact critical order from
  lines 1092–1100. The statement of Theorem 4.1 permits one component. Theorem 1.1 requires
  at least two. No unresolved translation of a numbered statement was identified.
  Intermediate algebra, narrative examples and individual moves within case arguments
  are grouped with the claims they support.

## Proof ledger

| v4 location and TeX lines | Lean declarations in namespace `EvenForest` | Inputs and argument |
|---|---|---|
| **Prelim** | | |
| §1.1, §1.3 · 519–522, 564 | **C** [`monotoneAR`](EvenForest/Packing.lean#L87), **C** [`mergeColors`](EvenForest/Finite.lean#L163), **C** [`threshold`](EvenForest/Finite.lean#L190) | Maximum over feasible counts and subgraph containment |
| §1.3 · 564, 1011–1018 | **C** [`extendRainbow`](EvenForest/Finite.lean#L202), **C** [`repSize`](EvenForest/Finite.lean#L229), **C** [`exchange`](EvenForest/Finite.lean#L237), **C** [`repCopy`](EvenForest/Packing.lean#L76), **C** [`deletionLoss`](EvenForest/Deletion.lean#L52), **C** [`deletionBound`](EvenForest/Deletion.lean#L122), **C** [`deletionMin`](EvenForest/Deletion.lean#L144) | Extend a rainbow graph, count representative edges, restrict the host after deletion |
| §1.1 (1.1), §1.3 (1.2) · 524–528, 589–600 | **E** [`matchingSpanning`](EvenForest/Prelim.lean#L11), **E** [`matchingNonspanning`](EvenForest/Prelim.lean#L14) | External CLT, FKSS and HY |
| §1.1 · 529–536 | **C** [`oppositePairConstruction`](EvenForest/Prelim.lean#L57), **C** [`twoEdgesAvoidance`](EvenForest/Prelim.lean#L23), **C** [`twoEdgesFour`](EvenForest/Prelim.lean#L71), **C** [`twoEdgesLarger`](EvenForest/Prelim.lean#L94), **C** [`matchingBranches`](EvenForest/Prelim.lean#L198), **D** [`antiRamsey_matching`](EvenForest/Prelim.lean#L207) | Opposite pairs, common disjoint edge, both matching formulas |
| §1.3 · 566–589, 673–690, 723–736 | **C** [`sandwich`](EvenForest/Packing.lean#L207), **C** [`splitExists`](EvenForest/Packing.lean#L245), **C** [`concatenate`](EvenForest/Packing.lean#L264), **C** [`reserveEdge`](EvenForest/Packing.lean#L270), **C** [`onlyTwoEdges`](EvenForest/Packing.lean#L299), **C** [`onlyTwoFours`](EvenForest/Packing.lean#L302) | Matching inclusion, path concatenation and component order sums |
| §1.3 and §3 · 690, 986 | **E** [`fangTwoFours`](EvenForest/Prelim.lean#L224) | External FGLX Thm 10 |
| §2.1 Lemma 2.1 · 799–821 | **C** [`cliqueKConstruction`](EvenForest/Lower.lean#L177), **C** [`cliqueKLower`](EvenForest/Lower.lean#L182) | Clique coloring on 2m−3 vertices |
| §2.1 Lemma 2.2 · 824–847 | **C** [`cliqueCConstruction`](EvenForest/Lower.lean#L188), **C** [`cliqueCLower`](EvenForest/Lower.lean#L193) | Clique coloring on 2m−2 vertices, no component of order 1 or 2 |
| §2.2 Lemma 2.3 · 853–890 | **C** [`linearConstruction`](EvenForest/Lower.lean#L200), **C** [`linearLower`](EvenForest/Lower.lean#L206) | Linear coloring and the perfect matching from sandwich |
| §2.2 Corollary 2.4 · 893–917 | **C** [`pairLower`](EvenForest/Lower.lean#L212) | cliqueCLower and linearLower |
| §1.3 (1.4) · 629–667, 703–715 | **C** [`crossover`](EvenForest/Prelim.lean#L163), **C** [`baseGap`](EvenForest/Prelim.lean#L178), **C** [`linearStep`](EvenForest/Prelim.lean#L191) | K, C, L, pairStart and parity arithmetic |
| **Inputs** | | |
| §3.1 (3.3), (3.4) · 1134–1150 | **E** [`kopylovCycle`](EvenForest/Inputs.lean#L14), **E** [`fklvStability`](EvenForest/Inputs.lean#L18) | External Kopylov and FKLV Thm 2.3, odd stability threshold |
| App. A · 2091–2095, 2117 | **E** [`fklvDense`](EvenForest/Inputs.lean#L23), **E** [`fklvLift`](EvenForest/Inputs.lean#L27) | External FKLV Lemmas 4.6 and 3.1 for odd k |
| §3.1 · 1191–1198, 1267–1275, 1354–1361 | **E** [`cycleFormula`](EvenForest/Inputs.lean#L34), **E** [`woodall`](EvenForest/Inputs.lean#L37), **E** [`faudreeSchelp`](EvenForest/Inputs.lean#L40) | External Cycle, Woodall and FS/Kop |
| §4.1 · 1677, 1710–1713, 1783–1787, 1841 | **E** [`egPath`](EvenForest/Inputs.lean#L44), **E** [`egCycle`](EvenForest/Inputs.lean#L47), **E** [`connectedPathBound`](EvenForest/Inputs.lean#L50), **E** [`ore`](EvenForest/Inputs.lean#L54) | External Erdős–Gallai via FKLV 1.1–1.2, Kop/BGLS and Ore |
| App. A · 2149 | **E** [`hall`](EvenForest/Inputs.lean#L59) | External Hall |
| §3.1 (3.2) · 1081–1085, 1228 | **E** [`suzukiForest`](EvenForest/Inputs.lean#L80), **E** [`partitionFormula`](EvenForest/Inputs.lean#L82), **E** [`spanningCriterion`](EvenForest/Inputs.lean#L86) | External SuzukiForest, Edmonds specialization and AA/Suzuki criterion |
| §3.1 · 1087–1090 | **O** [`tightPartition`](EvenForest/Inputs.lean#L95), **D** [`badPartition`](EvenForest/Inputs.lean#L167) | partitionFormula, tightness of the internal and crossing counts |
| **LongPath** | | |
| §3.2 Lemma 3.4 · 1383–1406 | **C** [`maximizeComponent`](EvenForest/LongPath.lean#L17), **C** [`noSmallBridge`](EvenForest/LongPath.lean#L26), **C** [`largeComponent`](EvenForest/LongPath.lean#L51), **C** [`longestInComponent`](EvenForest/LongPath.lean#L65), **C** [`forceLongPath`](EvenForest/LongPath.lean#L83) | Maximize component order, exclude bridges, exchange and close a longest path |
| §3.2 · 1415–1446 | **O** [`outsidePositions`](EvenForest/LongPath.lean#L96), **O** [`singletonComplete`](EvenForest/LongPath.lean#L100), **O** [`completeCrossPath`](EvenForest/LongPath.lean#L104) | forceLongPath, endpoint degree equality and one host edge |
| §3.2 · 1448–1460 | **O** [`insertOutside`](EvenForest/LongPath.lean#L113), **O** [`balancedWings`](EvenForest/LongPath.lean#L116), **O** [`wingsPair`](EvenForest/LongPath.lean#L120) | outsidePositions, insertion and equal halves |
| §3.2 Lemma 3.5 · 1409–1461 | **D** [`splitLongPath`](EvenForest/LongPath.lean#L149) | forceLongPath and both outside-path alternatives |
| §4.2 Lemma 4.2 · 1963–1991 | **C** [`reservePositions`](EvenForest/LongPath.lean#L158), **C** [`replaceOddEndpoint`](EvenForest/LongPath.lean#L201), **C** [`forceD`](EvenForest/LongPath.lean#L252) | forceLongPath, reserve a host edge and replace one odd position |
| **PathBase** | | |
| App. A · 2008–2012 | **C** [`pathConstruction`](EvenForest/PathBase.lean#L92), **C** [`pathLower`](EvenForest/PathBase.lean#L107) | cliqueCLower and a two-color complement |
| App. A · 2024–2031 | **O** [`incidentChoice`](EvenForest/PathBase.lean#L121), **O** [`denseCorePath`](EvenForest/PathBase.lean#L126), **O** [`balancedCycle`](EvenForest/PathBase.lean#L129), **O** [`nearBipartitePath`](EvenForest/PathBase.lean#L133) | incidentChoice, Ore and balanced bipartite closure |
| App. A · 2034–2083 | **O** [`pathPartRange`](EvenForest/PathBase.lean#L149), **O** [`fullPathPart`](EvenForest/PathBase.lean#L153), **O** [`longestThreeStar`](EvenForest/PathBase.lean#L160), **O** [`shorterPathPart`](EvenForest/PathBase.lean#L164), **D** [`pathConnected`](EvenForest/PathBase.lean#L171) | badPartition, egPath, denseCorePath, connectedPathBound and the star case |
| App. A · 2086–2087 | **O** [`sixClosure`](EvenForest/PathBase.lean#L208), **O** [`sixLowFour`](EvenForest/PathBase.lean#L212), **D** [`pathSix`](EvenForest/PathBase.lean#L216) | pathConnected, maximal extension, denseCorePath and the four low degrees |
| App. A · 2090–2109 | **O** [`coneBound`](EvenForest/PathBase.lean#L249), **O** [`coneBipartite`](EvenForest/PathBase.lean#L254), **O** [`strictStability`](EvenForest/PathBase.lean#L258), **O** [`onlyEquality`](EvenForest/PathBase.lean#L263) | Universal vertex, fklvStability, fklvDense and both configurations |
| App. A · 2112–2133 | **O** [`afterContraction`](EvenForest/PathBase.lean#L268), **O** [`contractionLeaves`](EvenForest/PathBase.lean#L275), **O** [`secondContraction`](EvenForest/PathBase.lean#L280), **D** [`triangleLower`](EvenForest/PathBase.lean#L285), **D** [`allCommon`](EvenForest/PathBase.lean#L312) | Contract a thin edge, fklvStability, fklvDense, fklvLift, second contraction and exchange |
| **Equality** | | |
| App. A · 2135–2147 | **O** [`lowStructure`](EvenForest/Equality.lean#L25) | allCommon and the equality color count |
| App. A · 2149–2153 | **D** [`gapSelection`](EvenForest/Equality.lean#L49), **O** [`hallAssembly`](EvenForest/Equality.lean#L92) | Hall on common choices in consecutive gaps |
| App. A · 2155–2161 | **O** [`fourObstruction`](EvenForest/Equality.lean#L96), **O** [`sixNineEdges`](EvenForest/Equality.lean#L103), **O** [`fourEdgeForest`](EvenForest/Equality.lean#L105), **O** [`fourFinish`](EvenForest/Equality.lean#L110) | lowStructure, hallAssembly, connectedPathBound and a four-edge forest |
| App. A · 2163–2176 | **O** [`noFourClassification`](EvenForest/Equality.lean#L121), **O** [`matchingAssembly`](EvenForest/Equality.lean#L125), **O** [`forkAssembly`](EvenForest/Equality.lean#L128), **O** [`starTriangleAssembly`](EvenForest/Equality.lean#L132), **D** [`equalityMin`](EvenForest/Equality.lean#L140) | fourFinish, matching, fork with disjoint edge, star and triangle cases, exchange and hallAssembly |
| **Appendix** | | |
| App. A · 2180–2188 | **C** [`inductionConnected`](EvenForest/Appendix.lean#L13) | Maximizing representative and largeComponent |
| App. A · 2190–2203 | **O** [`prescribedPositions`](EvenForest/Appendix.lean#L41), **O** [`rotateOutside`](EvenForest/Appendix.lean#L45), **O** [`replaceHalves`](EvenForest/Appendix.lean#L49), **O** [`wingsPath`](EvenForest/Appendix.lean#L52), **O** [`prependOutside`](EvenForest/Appendix.lean#L55), **D** [`pathFinish`](EvenForest/Appendix.lean#L59) | Prescribed start, rotation, three cliques or outside singletons |
| App. A · 2014–2021, 2180–2204 | **D** [`pathBase`](EvenForest/Appendix.lean#L127) | pathSix, pathConnected, onlyEquality, equalityMin, longestInComponent and pathFinish |
| App. A · 2180–2204 | **D** [`pathStep`](EvenForest/Appendix.lean#L147) | deletionMin, linearStep, inductionConnected and pathFinish |
| App. A Theorem A.1 · 1999–2006 | **D** [`yuanEvenPath`](EvenForest/Appendix.lean#L168) | Yuan's cited even case, derived here from pathLower, pathBase and pathStep |
| **Cycles** | | |
| §1.3 (1.3), §3 (3.1) · 615–628, 940–1029 | **D** [`initialBounds`](EvenForest/Cycles.lean#L34), **D** [`pairClique`](EvenForest/Cycles.lean#L42), **D** [`criticalDegree`](EvenForest/Cycles.lean#L51) | sandwich, monotoneAR, cliqueCLower, linearLower, yuanEvenPath, crossover, baseGap and deletionBound |
| §3.1 Lemma 3.2 · 1092–1132 | **C** [`unattachedComponent`](EvenForest/Cycles.lean#L64), **D** [`noConsecutive`](EvenForest/Cycles.lean#L86), **C** [`outsideColors`](EvenForest/Cycles.lean#L111), **O** [`forbiddenAttachments`](EvenForest/Cycles.lean#L169), **O** [`cycleSplitting`](EvenForest/Cycles.lean#L174) | criticalDegree, outside colors, forbidden positions and nonconsecutive neighbors |
| §3.1 odd m ≥ 11 · 1153–1189 | **O** [`oddBlockCount`](EvenForest/Cycles.lean#L180), **D** [`largeOddTwoConnected`](EvenForest/Cycles.lean#L217), **O** [`criticalRim`](EvenForest/Cycles.lean#L227), **D** [`oddObstruction`](EvenForest/Cycles.lean#L231) | Block counts, kopylovCycle, unattachedComponent and cycleSplitting |
| §3.1 odd m = 5, 7, 9 · 1191–1216 | **D** [`cycleSmallValues`](EvenForest/Cycles.lean#L247), **O** [`oddSevenNine`](EvenForest/Cycles.lean#L258), **O** [`fiveDeletion`](EvenForest/Cycles.lean#L261), **C** [`fiveMin`](EvenForest/Cycles.lean#L264) | cycleFormula, deletionLoss, extendRainbow and criticalDegree |
| §3.1 even m ≥ 8 · 1228–1293 | **C** [`uniqueDisappearance`](EvenForest/Cycles.lean#L279), **O** [`disappearingIncidences`](EvenForest/Cycles.lean#L291), **O** [`threeGroupsBound`](EvenForest/Cycles.lean#L295), **D** [`evenConnected`](EvenForest/Cycles.lean#L300), **O** [`evenCut`](EvenForest/Cycles.lean#L311), **D** [`evenLargeRim`](EvenForest/Cycles.lean#L315) | Disappearing colors, spanningCriterion, Woodall and criticalRim |
| §3.1 Lemma 3.3 · 1295–1340 | **O** [`trimmedStability`](EvenForest/Cycles.lean#L332), **O** [`alternatingBound`](EvenForest/Cycles.lean#L338), **O** [`tenSwitch`](EvenForest/Cycles.lean#L346), **O** [`switchRim`](EvenForest/Cycles.lean#L349), **O** [`evenExchange`](EvenForest/Cycles.lean#L355) | cycleSplitting, fklvStability, alternating classes, tenSwitch and switchRim |
| §3.1 m = 6 · 1342–1377 | **D** [`pathSmallValues`](EvenForest/Cycles.lean#L358), **O** [`sixComponent`](EvenForest/Cycles.lean#L366), **O** [`sixTen`](EvenForest/Cycles.lean#L370), **O** [`sixEleven`](EvenForest/Cycles.lean#L373) | cycleSmallValues, criticalDegree, tenSwitch, faudreeSchelp and the components of order 10 or 11 |
| **Pairs** | | |
| §3 base · 992–1034, §3.1 | **D** [`fiveBase`](EvenForest/Pairs.lean#L12), **D** [`sixBase`](EvenForest/Pairs.lean#L26), **D** [`oddBase`](EvenForest/Pairs.lean#L48), **D** [`evenBase`](EvenForest/Pairs.lean#L62), **D** [`pairBase`](EvenForest/Pairs.lean#L80) | Odd and even obstructions, exceptional cases, splitLongPath for m = 5, threshold and reordering |
| §3 induction · 1036–1067 | **D** [`cheapDeletion`](EvenForest/Pairs.lean#L90), **D** [`pairStep`](EvenForest/Pairs.lean#L103) | splitLongPath, deletionBound and linearStep |
| §3 Theorem 3.1 · 923–931 | **D** [`twoPaths`](EvenForest/Pairs.lean#L114) | pairLower, pairClique, fangTwoFours, pairBase and pairStep |
| **Spanning** | | |
| §4.1 · 1585–1600 | **O** [`orientMatching`](EvenForest/Spanning.lean#L31), **D** [`arcThreshold`](EvenForest/Spanning.lean#L34) | Average endpoint orientations and matchingSpanning |
| §4.1 · 1602–1630 | **C** [`shortDirected`](EvenForest/Spanning.lean#L70), **O** [`directedCycleCase`](EvenForest/Spanning.lean#L155), **O** [`directedOpenCase`](EvenForest/Spanning.lean#L159), **O** [`missingArcStar`](EvenForest/Spanning.lean#L164), **O** [`directedEqualityCase`](EvenForest/Spanning.lean#L169), **D** [`directedBound`](EvenForest/Spanning.lean#L173) | Short directed paths, cycle and open cases, common head or tail at equality |
| §4.1 · 1632–1639 | **C** [`directedLift`](EvenForest/Spanning.lean#L226), **D** [`spanningD`](EvenForest/Spanning.lean#L285) | Rainbow perfect matching, extendRainbow, orientMatching, directedBound and directedLift |
| **Blocks** | | |
| §4 · 1506–1534, §4.1 (4.1)–(4.2) · 1641–1673 | **D** [`matchStart`](EvenForest/Blocks.lean#L38), **C** [`dCrossover`](EvenForest/Blocks.lean#L61), **C** [`hostRange`](EvenForest/Blocks.lean#L66), **C** [`firstHosts`](EvenForest/Blocks.lean#L82), **D** [`earlyColors`](EvenForest/Blocks.lean#L91) | Both matching formulas and exact doubled threshold |
| §4.1 · 1675–1677 | **O** [`chooseOutside`](EvenForest/Blocks.lean#L106), **O** [`openHamilton`](EvenForest/Blocks.lean#L109) | Disjoint host edges, discard both colors and Ore |
| §4.1 (4.3) · 1680–1717 | **O** [`partsCount`](EvenForest/Blocks.lean#L124), **O** [`largePart`](EvenForest/Blocks.lean#L131), **O** [`joinParts`](EvenForest/Blocks.lean#L134) | badPartition, largest part counting and egPath |
| §4.1 · 1719–1757 | **O** [`smallPartPaths`](EvenForest/Blocks.lean#L138), **O** [`exactPartHamilton`](EvenForest/Blocks.lean#L142), **O** [`exactPartFinish`](EvenForest/Blocks.lean#L145) | largePart, joinParts, egPath, Ore, chooseOutside and openHamilton |
| §4.1 · 1759–1827 | **O** [`biggerPartRange`](EvenForest/Blocks.lean#L149), **O** [`biggerPartBounds`](EvenForest/Blocks.lean#L154), **D** [`earlyConnected`](EvenForest/Blocks.lean#L158) | Previous part cases, egPath and connectedPathBound |
| §4.1 (4.4) · 1830–1864 | **O** [`blockAttachment`](EvenForest/Blocks.lean#L192), **O** [`outsideSearch`](EvenForest/Blocks.lean#L197), **C** [`longCycleGivesD`](EvenForest/Blocks.lean#L203), **O** [`getBlock`](EvenForest/Blocks.lean#L229), **O** [`longestBlock`](EvenForest/Blocks.lean#L240), **D** [`circumferenceLower`](EvenForest/Blocks.lean#L244) | Longest cycle block, unique attachment, depth-first search, egCycle and earlyColors |
| §4.1 · 1866–1907 | **C** [`largerBlockGap`](EvenForest/Blocks.lean#L274), **O** [`largerBlock`](EvenForest/Blocks.lean#L287) | longestBlock, circumferenceLower, kopylovCycle and largerBlockGap |
| §4.1 · 1909–1934 | **D** [`shortBlockEstimate`](EvenForest/Blocks.lean#L293), **C** [`shortBlockGap`](EvenForest/Blocks.lean#L318) | longestBlock, hostRange, convex estimate including m = 7, 8 |
| §4.1 · 1936–1958 | **O** [`fullBlock`](EvenForest/Blocks.lean#L347), **D** [`earlyD`](EvenForest/Blocks.lean#L351), **D** [`throughFirst`](EvenForest/Blocks.lean#L377), **D** [`baseD`](EvenForest/Blocks.lean#L385) | chooseOutside, openHamilton, earlyConnected, all three block cases, spanningD and matchStart |
| §4 · 1547–1567, §4.2 | **D** [`stepD`](EvenForest/Blocks.lean#L391), **D** [`nonspanningD`](EvenForest/Blocks.lean#L405) | throughFirst, baseD, deletionMin, linearStep and forceD |
| §4 Theorem 4.1 · 1467–1497 | **C** [`oneEdgeCase`](EvenForest/Blocks.lean#L421), **D** [`isolatedForest`](EvenForest/Blocks.lean#L429) | m = 1, identity at m = 2, sandwich, reserveEdge, monotoneAR, spanningD and nonspanningD |
| **EvenForest** | | |
| §1.2 Theorem 1.1 · 550–559, 784–786 | **D** [`antiRamsey_no_isolated_edge`](EvenForest.lean#L22), **D** [`antiRamsey_has_isolated_edge`](EvenForest.lean#L33), **D** [`antiRamsey_even_linear_forest`](EvenForest.lean#L41), **D** [`classification`](EvenForest.lean#L56) | splitExists, concatenate, monotoneAR, cliqueCLower, linearLower, twoPaths, isolatedForest and antiRamsey_matching |

## Dependency audit

These counts describe distinct open statements reached by the current proof terms
after importing the root module. The underlying results of admitted lemmas may
introduce further dependencies when proved. The complete ledger above includes them.

| Result | Open internal | External |
|---|---:|---:|
| **C** [`twoEdgesFour`](EvenForest/Prelim.lean#L71) | 0 | 0 |
| **C** [`twoEdgesLarger`](EvenForest/Prelim.lean#L94) | 0 | 0 |
| **C** [`twoEdgeClassification`](EvenForest.lean#L13) | 0 | 0 |
| **C** [`noEdgeLower`](EvenForest/Cycles.lean#L23) | 0 | 0 |
| **C** [`isolatedLower`](EvenForest.lean#L7) | 0 | 0 |
| **C** [`forceLongPath`](EvenForest/LongPath.lean#L83) | 0 | 0 |
| **C** [`forceD`](EvenForest/LongPath.lean#L252) | 0 | 0 |
| **C** [`isolatedPropagation`](EvenForest/LongPath.lean#L299) | 0 | 0 |
| **C** [`longCycleGivesD`](EvenForest/Blocks.lean#L203) | 0 | 0 |
| **C** [`pathLower`](EvenForest/PathBase.lean#L107) | 0 | 0 |
| **C** [`inductionConnected`](EvenForest/Appendix.lean#L13) | 0 | 0 |
| **D** [`yuanEvenPath`](EvenForest/Appendix.lean#L168) | 20 | 2 |
| **D** [`splitLongPath`](EvenForest/LongPath.lean#L149) | 6 | 0 |
| **D** [`twoPaths`](EvenForest/Pairs.lean#L114) | 38 | 3 |
| **D** [`spanningD`](EvenForest/Spanning.lean#L285) | 4 | 1 |
| **D** [`nonspanningD`](EvenForest/Blocks.lean#L405) | 14 | 4 |
| **D** [`isolatedForest`](EvenForest/Blocks.lean#L429) | 14 | 4 |
| **D** [`antiRamsey_no_isolated_edge`](EvenForest.lean#L22) | 38 | 3 |
| **D** [`antiRamsey_has_isolated_edge`](EvenForest.lean#L33) | 14 | 4 |
| **D** [`classification`](EvenForest.lean#L56) | 51 | 5 |
| **D** [`antiRamsey_even_linear_forest`](EvenForest.lean#L41) | 51 | 5 |

### Open dependencies currently reached by the main formula

* **Appendix** · **O** [`prependOutside`](EvenForest/Appendix.lean#L55), **O** [`prescribedPositions`](EvenForest/Appendix.lean#L41), **O** [`replaceHalves`](EvenForest/Appendix.lean#L49), **O** [`wingsPath`](EvenForest/Appendix.lean#L52)
* **Blocks** · **O** [`biggerPartBounds`](EvenForest/Blocks.lean#L154), **O** [`exactPartFinish`](EvenForest/Blocks.lean#L145), **O** [`exactPartHamilton`](EvenForest/Blocks.lean#L142), **O** [`fullBlock`](EvenForest/Blocks.lean#L347), **O** [`getBlock`](EvenForest/Blocks.lean#L229), **O** [`joinParts`](EvenForest/Blocks.lean#L134), **O** [`largerBlock`](EvenForest/Blocks.lean#L287), **O** [`longestBlock`](EvenForest/Blocks.lean#L240), **O** [`smallPartPaths`](EvenForest/Blocks.lean#L138)
* **Cycles** · **O** [`criticalRim`](EvenForest/Cycles.lean#L227), **O** [`cycleSplitting`](EvenForest/Cycles.lean#L174), **O** [`disappearingIncidences`](EvenForest/Cycles.lean#L291), **O** [`evenCut`](EvenForest/Cycles.lean#L311), **O** [`evenExchange`](EvenForest/Cycles.lean#L355), **O** [`fiveDeletion`](EvenForest/Cycles.lean#L261), **O** [`oddBlockCount`](EvenForest/Cycles.lean#L180), **O** [`oddSevenNine`](EvenForest/Cycles.lean#L258), **O** [`sixComponent`](EvenForest/Cycles.lean#L366), **O** [`sixEleven`](EvenForest/Cycles.lean#L373), **O** [`sixTen`](EvenForest/Cycles.lean#L370), **O** [`threeGroupsBound`](EvenForest/Cycles.lean#L295)
* **Equality** · **O** [`forkAssembly`](EvenForest/Equality.lean#L128), **O** [`fourFinish`](EvenForest/Equality.lean#L110), **O** [`hallAssembly`](EvenForest/Equality.lean#L92), **O** [`matchingAssembly`](EvenForest/Equality.lean#L125), **O** [`noFourClassification`](EvenForest/Equality.lean#L121), **O** [`starTriangleAssembly`](EvenForest/Equality.lean#L132)
* **Inputs** · **E** [`partitionFormula`](EvenForest/Inputs.lean#L82), **E** [`spanningCriterion`](EvenForest/Inputs.lean#L86), **O** [`tightPartition`](EvenForest/Inputs.lean#L95)
* **LongPath** · **O** [`balancedWings`](EvenForest/LongPath.lean#L116), **O** [`completeCrossPath`](EvenForest/LongPath.lean#L104), **O** [`insertOutside`](EvenForest/LongPath.lean#L113), **O** [`outsidePositions`](EvenForest/LongPath.lean#L96), **O** [`singletonComplete`](EvenForest/LongPath.lean#L100), **O** [`wingsPair`](EvenForest/LongPath.lean#L120)
* **PathBase** · **O** [`contractionLeaves`](EvenForest/PathBase.lean#L275), **O** [`denseCorePath`](EvenForest/PathBase.lean#L126), **O** [`fullPathPart`](EvenForest/PathBase.lean#L153), **O** [`onlyEquality`](EvenForest/PathBase.lean#L263), **O** [`pathPartRange`](EvenForest/PathBase.lean#L149), **O** [`secondContraction`](EvenForest/PathBase.lean#L280), **O** [`shorterPathPart`](EvenForest/PathBase.lean#L164), **O** [`sixClosure`](EvenForest/PathBase.lean#L208), **O** [`sixLowFour`](EvenForest/PathBase.lean#L212)
* **Prelim** · **E** [`fangTwoFours`](EvenForest/Prelim.lean#L224), **E** [`matchingNonspanning`](EvenForest/Prelim.lean#L14), **E** [`matchingSpanning`](EvenForest/Prelim.lean#L11)
* **Spanning** · **O** [`directedCycleCase`](EvenForest/Spanning.lean#L155), **O** [`directedEqualityCase`](EvenForest/Spanning.lean#L169), **O** [`directedOpenCase`](EvenForest/Spanning.lean#L159), **O** [`orientMatching`](EvenForest/Spanning.lean#L31)

### Supporting proofs

The finite lists and color palette arguments are in [Finite](EvenForest/Finite.lean).
[Deletion](EvenForest/Deletion.lean) handles vertex relabeling and color loss.
[Packing](EvenForest/Packing.lean) supplies the reductions. [Counting](EvenForest/Counting.lean)
and [Lower](EvenForest/Lower.lean) contain the constructions and cardinality arguments.
[PathTools](EvenForest/PathTools.lean), [Connectivity](EvenForest/Connectivity.lean)
and [Dirac](EvenForest/Dirac.lean) prove the component and long-path machinery.
[Positions](EvenForest/Positions.lean) treats insertion and the exact alternating
positions. [RimTools](EvenForest/RimTools.lean) opens and rotates cycles.
[Joining](EvenForest/Joining.lean) implements the appendix's middle-vertex exchange.
