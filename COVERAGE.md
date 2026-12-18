# Manuscript coverage

The reference is the 39-page **Disjoint-Even-Order-Paths.tex**, saved version 4 (2026-12-16),
titled *Anti-Ramsey Numbers of Disjoint Even-Order Paths*. The saved release and readback
TeX files agree. SHA-256 is `aed9603132a9f00110f06a85278977e4da818e6952430facf968bc0415e775a4`.
The corresponding 39-page PDF readback has SHA-256
`64b9c45732ab9d178e0b0059137d5c66899c722bdab20bc01162b28c0d7bf309`.
The older 22-page EJC v7 and arXiv v5 have different outlines. All numbering and line
ranges below use v4. No submission portal files were checked.

## How to read the map

All **199 original statements** and all **1,178 named theorems** including
supporting lemmas have checked proofs. **C** marks a proof whose transitive
axiom list contains only allowed axioms. This includes the 18 cited inputs.
[Theorem 1.1](THEOREM.md) has a separate statement comparison.

The last column describes the manuscript argument. The [dependency audit](#dependency-audit)
shows which citations the compiled proofs bypass. The manuscript entries retain their
original grouping even where definitions or proofs moved to supporting modules.
All 199 original theorem signatures and the existing definitions' types were
compared through `import EvenForest`, including implicit argument order.
The one correction is `outsideSearch` (§4.1, lines 1830–1845). It now requires
`1 ≤ m`, implied by the manuscript's early range `7 ≤ m`. At zero, `hasPath`
requires a nonempty path of order zero and hence the no-path hypothesis holds
vacuously. A triangle with a pendant vertex would then require a positive
root-path length plus the cycle order to be at most zero.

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
| §1.3 · 564, 1011–1018 | **C** [`extendRainbow`](EvenForest/Finite.lean#L202), **C** [`repSize`](EvenForest/Finite.lean#L229), **C** [`exchange`](EvenForest/Finite.lean#L237), **C** [`repCopy`](EvenForest/Packing.lean#L76), **C** [`deletionLoss`](EvenForest/Deletion.lean#L52), **C** [`deletionBound`](EvenForest/Deletion.lean#L133), **C** [`deletionMin`](EvenForest/Deletion.lean#L147) | Extend a rainbow graph, count representative edges, restrict the host after deletion |
| §1.1 (1.1), §1.3 (1.2) · 524–528, 589–600 | **C** [`matchingSpanning`](EvenForest/Prelim.lean#L163), **C** [`matchingNonspanning`](EvenForest/Prelim.lean#L279) | External CLT, FKSS and HY |
| §1.1 · 529–536 | **C** [`oppositePairConstruction`](EvenForest/Prelim.lean#L207), **C** [`twoEdgesAvoidance`](EvenForest/Prelim.lean#L173), **C** [`twoEdgesFour`](EvenForest/Prelim.lean#L221), **C** [`twoEdgesLarger`](EvenForest/Prelim.lean#L244), **C** [`matchingBranches`](EvenForest/Prelim.lean#L352), **C** [`antiRamsey_matching`](EvenForest/Prelim.lean#L361) | Opposite pairs, common disjoint edge, both matching formulas |
| §1.3 · 566–589, 673–690, 723–736 | **C** [`sandwich`](EvenForest/Packing.lean#L207), **C** [`splitExists`](EvenForest/Packing.lean#L245), **C** [`concatenate`](EvenForest/Packing.lean#L264), **C** [`reserveEdge`](EvenForest/Packing.lean#L270), **C** [`onlyTwoEdges`](EvenForest/Packing.lean#L299), **C** [`onlyTwoFours`](EvenForest/Packing.lean#L302) | Matching inclusion, path concatenation and component order sums |
| §1.3 and §3 · 690, 986 | **C** [`fangTwoFours`](EvenForest/Pairs.lean#L846) | External FGLX Thm 10 |
| §2.1 Lemma 2.1 · 799–821 | **C** [`cliqueKConstruction`](EvenForest/Lower.lean#L177), **C** [`cliqueKLower`](EvenForest/Lower.lean#L182) | Clique coloring on 2m−3 vertices |
| §2.1 Lemma 2.2 · 824–847 | **C** [`cliqueCConstruction`](EvenForest/Lower.lean#L188), **C** [`cliqueCLower`](EvenForest/Lower.lean#L193) | Clique coloring on 2m−2 vertices, no component of order 1 or 2 |
| §2.2 Lemma 2.3 · 853–890 | **C** [`linearConstruction`](EvenForest/Lower.lean#L200), **C** [`linearLower`](EvenForest/Lower.lean#L206) | Linear coloring and the perfect matching from sandwich |
| §2.2 Corollary 2.4 · 893–917 | **C** [`pairLower`](EvenForest/Lower.lean#L212) | cliqueCLower and linearLower |
| §1.3 (1.4) · 629–667, 703–715 | **C** [`crossover`](EvenForest/Prelim.lean#L317), **C** [`baseGap`](EvenForest/Prelim.lean#L332), **C** [`linearStep`](EvenForest/Prelim.lean#L345) | K, C, L, pairStart and parity arithmetic |
| **Inputs** | | |
| §3.1 (3.3), (3.4) · 1134–1150 | **C** [`kopylovCycle`](EvenForest/Bounds.lean#L1329), **C** [`fklvStability`](EvenForest/Stability.lean#L144) | External Kopylov and FKLV Thm 2.3, odd stability threshold |
| App. A · 2091–2095, 2117 | **C** [`fklvDense`](EvenForest/Bounds.lean#L177), **C** [`fklvLift`](EvenForest/Bounds.lean#L465) | External FKLV Lemmas 4.6 and 3.1 for odd k |
| §3.1 · 1191–1198, 1267–1275, 1354–1361 | **C** [`cycleFormula`](EvenForest/Inputs.lean#L13), **C** [`woodall`](EvenForest/Bounds.lean#L1552), **C** [`faudreeSchelp`](EvenForest/Bounds.lean#L1846) | External Cycle, Woodall and FS/Kop |
| §4.1 · 1677, 1710–1713, 1783–1787, 1841 | **C** [`egPath`](EvenForest/Bounds.lean#L598), **C** [`egCycle`](EvenForest/Bounds.lean#L938), **C** [`connectedPathBound`](EvenForest/Bounds.lean#L1870), **C** [`ore`](EvenForest/Bounds.lean#L1880) | External Erdős–Gallai via FKLV 1.1–1.2, Kop/BGLS and Ore |
| App. A · 2149 | **C** [`hall`](EvenForest/Bounds.lean#L2075) | External Hall |
| §3.1 (3.2) · 1081–1085, 1228 | **C** [`suzukiForest`](EvenForest/Inputs.lean#L31), **C** [`partitionFormula`](EvenForest/Bounds.lean#L2741), **C** [`spanningCriterion`](EvenForest/Bounds.lean#L2773) | External SuzukiForest, Edmonds specialization and AA/Suzuki criterion |
| §3.1 · 1087–1090 | **C** [`tightPartition`](EvenForest/Bounds.lean#L2307), **C** [`badPartition`](EvenForest/Bounds.lean#L2841) | partitionFormula, tightness of the internal and crossing counts |
| **LongPath** | | |
| §3.2 Lemma 3.4 · 1383–1406 | **C** [`maximizeComponent`](EvenForest/LongPath.lean#L19), **C** [`noSmallBridge`](EvenForest/LongPath.lean#L28), **C** [`largeComponent`](EvenForest/LongPath.lean#L53), **C** [`longestInComponent`](EvenForest/LongPath.lean#L67), **C** [`forceLongPath`](EvenForest/LongPath.lean#L85) | Maximize component order, exclude bridges, exchange and close a longest path |
| §3.2 · 1415–1446 | **C** [`outsidePositions`](EvenForest/LongPath.lean#L106), **C** [`singletonComplete`](EvenForest/LongPath.lean#L142), **C** [`completeCrossPath`](EvenForest/LongPath.lean#L259) | forceLongPath, endpoint degree equality and one host edge |
| §3.2 · 1448–1460 | **C** [`insertOutside`](EvenForest/LongPath.lean#L331), **C** [`balancedWings`](EvenForest/LongPath.lean#L403), **C** [`wingsPair`](EvenForest/LongPath.lean#L628) | outsidePositions, insertion and equal halves |
| §3.2 Lemma 3.5 · 1409–1461 | **C** [`splitLongPath`](EvenForest/LongPath.lean#L665) | forceLongPath and both outside-path alternatives |
| §4.2 Lemma 4.2 · 1963–1991 | **C** [`reservePositions`](EvenForest/LongPath.lean#L674), **C** [`replaceOddEndpoint`](EvenForest/LongPath.lean#L777), **C** [`forceD`](EvenForest/LongPath.lean#L826) | forceLongPath, reserve a host edge and replace one odd position |
| **PathBase** | | |
| App. A · 2008–2012 | **C** [`pathConstruction`](EvenForest/PathBase.lean#L93), **C** [`pathLower`](EvenForest/PathBase.lean#L108) | cliqueCLower and a two-color complement |
| App. A · 2024–2031 | **C** [`incidentChoice`](EvenForest/PathBase.lean#L122), **C** [`denseCorePath`](EvenForest/PathBase.lean#L185), **C** [`balancedCycle`](EvenForest/PathBase.lean#L441), **C** [`nearBipartitePath`](EvenForest/PathBase.lean#L516) | incidentChoice, Ore and balanced bipartite closure |
| App. A · 2034–2083 | **C** [`pathPartRange`](EvenForest/PathBase.lean#L717), **C** [`fullPathPart`](EvenForest/PathBase.lean#L752), **C** [`longestThreeStar`](EvenForest/PathBase.lean#L834), **C** [`shorterPathPart`](EvenForest/PathBase.lean#L931), **C** [`pathConnected`](EvenForest/PathBase.lean#L980) | badPartition, egPath, denseCorePath, connectedPathBound and the star case |
| App. A · 2086–2087 | **C** [`sixClosure`](EvenForest/PathBase.lean#L1477), **C** [`sixLowFour`](EvenForest/PathBase.lean#L1136), **C** [`pathSix`](EvenForest/PathBase.lean#L1569) | pathConnected, maximal extension, denseCorePath and the four low degrees |
| App. A · 2090–2109 | **C** [`coneBound`](EvenForest/PathBase.lean#L1278), **C** [`coneBipartite`](EvenForest/PathBase.lean#L1653), **C** [`strictStability`](EvenForest/PathBase.lean#L1784), **C** [`onlyEquality`](EvenForest/PathBase.lean#L1851) | Universal vertex, fklvStability, fklvDense and both configurations |
| App. A · 2112–2133 | **C** [`afterContraction`](EvenForest/PathBase.lean#L2058), **C** [`contractionLeaves`](EvenForest/PathBase.lean#L2380), **C** [`secondContraction`](EvenForest/PathBase.lean#L2449), **C** [`triangleLower`](EvenForest/PathBase.lean#L2507), **C** [`allCommon`](EvenForest/PathBase.lean#L2534) | Contract a thin edge, fklvStability, fklvDense, fklvLift, second contraction and exchange |
| **Equality** | | |
| App. A · 2135–2147 | **C** [`lowStructure`](EvenForest/Equality.lean#L88) | allCommon and the equality color count |
| App. A · 2149–2153 | **C** [`gapSelection`](EvenForest/Equality.lean#L160), **C** [`hallAssembly`](EvenForest/Equality.lean#L266) | Hall on common choices in consecutive gaps |
| App. A · 2155–2161 | **C** [`fourObstruction`](EvenForest/Equality.lean#L544), **C** [`sixNineEdges`](EvenForest/Equality.lean#L630), **C** [`fourEdgeForest`](EvenForest/Equality.lean#L813), **C** [`fourFinish`](EvenForest/Equality.lean#L923) | lowStructure, hallAssembly, connectedPathBound and a four-edge forest |
| App. A · 2163–2176 | **C** [`noFourClassification`](EvenForest/Equality.lean#L1040), **C** [`matchingAssembly`](EvenForest/Equality.lean#L1287), **C** [`forkAssembly`](EvenForest/Equality.lean#L1360), **C** [`starTriangleAssembly`](EvenForest/Equality.lean#L1758), **C** [`equalityMin`](EvenForest/Equality.lean#L1785) | fourFinish, matching, fork with disjoint edge, star and triangle cases, exchange and hallAssembly |
| **Appendix** | | |
| App. A · 2180–2188 | **C** [`inductionConnected`](EvenForest/Appendix.lean#L13) | Maximizing representative and largeComponent |
| App. A · 2190–2203 | **C** [`prescribedPositions`](EvenForest/Appendix.lean#L41), **C** [`rotateOutside`](EvenForest/Appendix.lean#L181), **C** [`replaceHalves`](EvenForest/Appendix.lean#L199), **C** [`wingsPath`](EvenForest/Appendix.lean#L289), **C** [`prependOutside`](EvenForest/Appendix.lean#L293), **C** [`pathFinish`](EvenForest/Appendix.lean#L304) | Prescribed start, rotation, three cliques or outside singletons |
| App. A · 2014–2021, 2180–2204 | **C** [`pathBase`](EvenForest/Appendix.lean#L372) | pathSix, pathConnected, onlyEquality, equalityMin, longestInComponent and pathFinish |
| App. A · 2180–2204 | **C** [`pathStep`](EvenForest/Appendix.lean#L392) | deletionMin, linearStep, inductionConnected and pathFinish |
| App. A Theorem A.1 · 1999–2006 | **C** [`yuanEvenPath`](EvenForest/Appendix.lean#L413) | Yuan's cited even case, derived here from pathLower, pathBase and pathStep |
| **Cycles** | | |
| §1.3 (1.3), §3 (3.1) · 615–628, 940–1029 | **C** [`initialBounds`](EvenForest/Cycles.lean#L34), **C** [`pairClique`](EvenForest/Cycles.lean#L42), **C** [`criticalDegree`](EvenForest/Cycles.lean#L51) | sandwich, monotoneAR, cliqueCLower, linearLower, yuanEvenPath, crossover, baseGap and deletionBound |
| §3.1 Lemma 3.2 · 1092–1132 | **C** [`unattachedComponent`](EvenForest/Cycles.lean#L64), **C** [`noConsecutive`](EvenForest/Cycles.lean#L86), **C** [`outsideColors`](EvenForest/Cycles.lean#L111), **C** [`forbiddenAttachments`](EvenForest/Cycles.lean#L278), **C** [`cycleSplitting`](EvenForest/Cycles.lean#L377) | criticalDegree, outside colors, forbidden positions and nonconsecutive neighbors |
| §3.1 odd m ≥ 11 · 1153–1189 | **C** [`oddBlockCount`](EvenForest/Cycles.lean#L474), **C** [`largeOddTwoConnected`](EvenForest/Cycles.lean#L582), **C** [`criticalRim`](EvenForest/Cycles.lean#L701), **C** [`oddObstruction`](EvenForest/Cycles.lean#L709) | Block counts, kopylovCycle, unattachedComponent and cycleSplitting |
| §3.1 odd m = 5, 7, 9 · 1191–1216 | **C** [`cycleSmallValues`](EvenForest/Inputs.lean#L18), **C** [`oddSevenNine`](EvenForest/Cycles.lean#L1338), **C** [`fiveDeletion`](EvenForest/Cycles.lean#L1341), **C** [`fiveMin`](EvenForest/Cycles.lean#L764) | cycleFormula, deletionLoss, extendRainbow and criticalDegree |
| §3.1 even m ≥ 8 · 1228–1293 | **C** [`uniqueDisappearance`](EvenForest/Cycles.lean#L779), **C** [`disappearingIncidences`](EvenForest/Cycles.lean#L951), **C** [`threeGroupsBound`](EvenForest/Cycles.lean#L1057), **C** [`evenConnected`](EvenForest/Cycles.lean#L1071), **C** [`evenCut`](EvenForest/Cycles.lean#L1235), **C** [`evenLargeRim`](EvenForest/Cycles.lean#L1346) | Disappearing colors, spanningCriterion, Woodall and criticalRim |
| §3.1 Lemma 3.3 · 1295–1340 | **C** [`trimmedStability`](EvenForest/Cycles.lean#L2007), **C** [`alternatingBound`](EvenForest/Cycles.lean#L1793), **C** [`tenSwitch`](EvenForest/Cycles.lean#L1409), **C** [`switchRim`](EvenForest/Cycles.lean#L1517), **C** [`evenExchange`](EvenForest/Cycles.lean#L2038) | cycleSplitting, fklvStability, alternating classes, tenSwitch and switchRim |
| §3.1 m = 6 · 1342–1377 | **C** [`pathSmallValues`](EvenForest/Cycles.lean#L2082), **C** [`sixComponent`](EvenForest/Cycles.lean#L2238), **C** [`sixTen`](EvenForest/Cycles.lean#L2351), **C** [`sixEleven`](EvenForest/Cycles.lean#L2543) | cycleSmallValues, criticalDegree, tenSwitch, faudreeSchelp and the components of order 10 or 11 |
| **Pairs** | | |
| §3 base · 992–1034, §3.1 | **C** [`fiveBase`](EvenForest/Pairs.lean#L12), **C** [`sixBase`](EvenForest/Pairs.lean#L26), **C** [`oddBase`](EvenForest/Pairs.lean#L48), **C** [`evenBase`](EvenForest/Pairs.lean#L62), **C** [`pairBase`](EvenForest/Pairs.lean#L80) | Odd and even obstructions, exceptional cases, splitLongPath for m = 5, threshold and reordering |
| §3 induction · 1036–1067 | **C** [`cheapDeletion`](EvenForest/Pairs.lean#L90), **C** [`pairStep`](EvenForest/Pairs.lean#L103) | splitLongPath, deletionBound and linearStep |
| §3 Theorem 3.1 · 923–931 | **C** [`twoPaths`](EvenForest/Pairs.lean#L870) | pairLower, pairClique, fangTwoFours, pairBase and pairStep |
| **Spanning** | | |
| §4.1 · 1585–1600 | **C** [`orientMatching`](EvenForest/Spanning.lean#L241), **C** [`arcThreshold`](EvenForest/Spanning.lean#L296) | Average endpoint orientations and matchingSpanning |
| §4.1 · 1602–1630 | **C** [`shortDirected`](EvenForest/Spanning.lean#L319), **C** [`directedCycleCase`](EvenForest/Spanning.lean#L763), **C** [`directedOpenCase`](EvenForest/Spanning.lean#L785), **C** [`missingArcStar`](EvenForest/Spanning.lean#L957), **C** [`directedEqualityCase`](EvenForest/Spanning.lean#L1041), **C** [`directedBound`](EvenForest/Spanning.lean#L1114) | Short directed paths, cycle and open cases, common head or tail at equality |
| §4.1 · 1632–1639 | **C** [`directedLift`](EvenForest/Spanning.lean#L1126), **C** [`spanningD`](EvenForest/Spanning.lean#L1185) | Rainbow perfect matching, extendRainbow, orientMatching, directedBound and directedLift |
| **Blocks** | | |
| §4 · 1506–1534, §4.1 (4.1)–(4.2) · 1641–1673 | **C** [`matchStart`](EvenForest/Blocks.lean#L38), **C** [`dCrossover`](EvenForest/Blocks.lean#L61), **C** [`hostRange`](EvenForest/Blocks.lean#L66), **C** [`firstHosts`](EvenForest/Blocks.lean#L82), **C** [`earlyColors`](EvenForest/Blocks.lean#L91) | Both matching formulas and exact doubled threshold |
| §4.1 · 1675–1677 | **C** [`chooseOutside`](EvenForest/Blocks.lean#L153), **C** [`openHamilton`](EvenForest/Blocks.lean#L252) | Disjoint host edges, discard both colors and Ore |
| §4.1 (4.3) · 1680–1717 | **C** [`partsCount`](EvenForest/Blocks.lean#L394), **C** [`largePart`](EvenForest/Blocks.lean#L481), **C** [`joinParts`](EvenForest/Blocks.lean#L529) | badPartition, largest part counting and egPath |
| §4.1 · 1719–1757 | **C** [`smallPartPaths`](EvenForest/Blocks.lean#L635), **C** [`exactPartHamilton`](EvenForest/Blocks.lean#L656), **C** [`exactPartFinish`](EvenForest/Blocks.lean#L726) | largePart, joinParts, egPath, Ore, chooseOutside and openHamilton |
| §4.1 · 1759–1827 | **C** [`biggerPartRange`](EvenForest/Blocks.lean#L857), **C** [`biggerPartBounds`](EvenForest/Blocks.lean#L956), **C** [`earlyConnected`](EvenForest/Blocks.lean#L970) | Previous part cases, egPath and connectedPathBound |
| §4.1 (4.4) · 1830–1864 | **C** [`blockAttachment`](EvenForest/Blocks.lean#L1095), **C** [`outsideSearch`](EvenForest/Blocks.lean#L1315), **C** [`longCycleGivesD`](EvenForest/Blocks.lean#L1335), **C** [`getBlock`](EvenForest/Blocks.lean#L1410), **C** [`longestBlock`](EvenForest/Blocks.lean#L1530), **C** [`circumferenceLower`](EvenForest/Blocks.lean#L1554) | Longest cycle block, unique attachment, depth-first search, egCycle and earlyColors |
| §4.1 · 1866–1907 | **C** [`largerBlockGap`](EvenForest/Blocks.lean#L1584), **C** [`largerBlock`](EvenForest/Blocks.lean#L1635) | longestBlock, circumferenceLower, kopylovCycle and largerBlockGap |
| §4.1 · 1909–1934 | **C** [`shortBlockEstimate`](EvenForest/Blocks.lean#L1654), **C** [`shortBlockGap`](EvenForest/Blocks.lean#L1679) | longestBlock, hostRange, convex estimate including m = 7, 8 |
| §4.1 · 1936–1958 | **C** [`fullBlock`](EvenForest/Blocks.lean#L1708), **C** [`earlyD`](EvenForest/Blocks.lean#L1741), **C** [`throughFirst`](EvenForest/Blocks.lean#L1767), **C** [`baseD`](EvenForest/Blocks.lean#L1775) | chooseOutside, openHamilton, earlyConnected, all three block cases, spanningD and matchStart |
| §4 · 1547–1567, §4.2 | **C** [`stepD`](EvenForest/Blocks.lean#L1781), **C** [`nonspanningD`](EvenForest/Blocks.lean#L1795) | throughFirst, baseD, deletionMin, linearStep and forceD |
| §4 Theorem 4.1 · 1467–1497 | **C** [`oneEdgeCase`](EvenForest/Spanning.lean#L1213), **C** [`isolatedForest`](EvenForest/Blocks.lean#L1810) | m = 1, identity at m = 2, sandwich, reserveEdge, monotoneAR, spanningD and nonspanningD |
| **EvenForest** | | |
| §1.2 Theorem 1.1 · 550–559, 784–786 | **C** [`antiRamsey_no_isolated_edge`](EvenForest/Main.lean#L22), **C** [`antiRamsey_has_isolated_edge`](EvenForest/Main.lean#L33), **C** [`antiRamsey_even_linear_forest`](EvenForest/Main.lean#L41), **C** [`classification`](EvenForest/Main.lean#L56) | splitExists, concatenate, monotoneAR, cliqueCLower, linearLower, twoPaths, isolatedForest and antiRamsey_matching |

## Dependency audit

The full build includes every proof module. The table gives the number of
admitted internal and external dependencies reached by the indicated declarations.
The checked comparison statements [`classification_expanded`](EvenForest/Main.lean#L66) and [`classification_maximum`](EvenForest/Main.lean#L84) expose the arithmetic and the maximum-avoiding convention directly.

| Result | Internal admissions | External admissions |
|---|---:|---:|
| **C** [`cycleFormula`](EvenForest/Inputs.lean#L13) | 0 | 0 |
| **C** [`cycleSmallValues`](EvenForest/Inputs.lean#L18) | 0 | 0 |
| **C** [`suzukiForest`](EvenForest/Inputs.lean#L31) | 0 | 0 |
| **C** [`fklvStability`](EvenForest/Stability.lean#L144) | 0 | 0 |
| **C** [`stableBase`](EvenForest/Stability.lean#L79) | 0 | 0 |
| **C** [`stableDescent`](EvenForest/Stability.lean#L112) | 0 | 0 |
| **C** [`stableCore`](EvenForest/Stability.lean#L30) | 0 | 0 |
| **C** [`stableDense`](EvenForest/StabilityTools.lean#L354) | 0 | 0 |
| **C** [`stableDegree`](EvenForest/StabilityTools.lean#L1055) | 0 | 0 |
| **C** [`diracDense`](EvenForest/DiracEquality.lean#L1148) | 0 | 0 |
| **C** [`diracCrossingCases`](EvenForest/DiracEquality.lean#L1111) | 0 | 0 |
| **C** [`contractChoice`](EvenForest/StabilityTools.lean#L106) | 0 | 0 |
| **C** [`contractCirc`](EvenForest/StabilityTools.lean#L152) | 0 | 0 |
| **C** [`contractLoss`](EvenForest/StabilityTools.lean#L243) | 0 | 0 |
| **C** [`fangTwoFours`](EvenForest/Pairs.lean#L846) | 0 | 0 |
| **C** [`matchingSpanning`](EvenForest/Prelim.lean#L163) | 0 | 0 |
| **C** [`antiRamsey_matching`](EvenForest/Prelim.lean#L361) | 0 | 0 |
| **C** [`arcThreshold`](EvenForest/Spanning.lean#L296) | 0 | 0 |
| **C** [`kopylovCycle`](EvenForest/Bounds.lean#L1329) | 0 | 0 |
| **C** [`twoVines`](EvenForest/Vines.lean#L138) | 0 | 0 |
| **C** [`vinePair`](EvenForest/Vines.lean#L338) | 0 | 0 |
| **C** [`kopylovPathCycle`](EvenForest/Vines.lean#L796) | 0 | 0 |
| **C** [`woodall`](EvenForest/Bounds.lean#L1552) | 0 | 0 |
| **C** [`faudreeSchelp`](EvenForest/Bounds.lean#L1846) | 0 | 0 |
| **C** [`matchingNonspanning`](EvenForest/Prelim.lean#L279) | 0 | 0 |
| **C** [`egPath`](EvenForest/Bounds.lean#L598) | 0 | 0 |
| **C** [`egCycle`](EvenForest/Bounds.lean#L938) | 0 | 0 |
| **C** [`hall`](EvenForest/Bounds.lean#L2075) | 0 | 0 |
| **C** [`fklvDense`](EvenForest/Bounds.lean#L177) | 0 | 0 |
| **C** [`fklvLift`](EvenForest/Bounds.lean#L465) | 0 | 0 |
| **C** [`partitionFormula`](EvenForest/Bounds.lean#L2741) | 0 | 0 |
| **C** [`spanningCriterion`](EvenForest/Bounds.lean#L2773) | 0 | 0 |
| **C** [`tightPartition`](EvenForest/Bounds.lean#L2307) | 0 | 0 |
| **C** [`twoEdgesFour`](EvenForest/Prelim.lean#L221) | 0 | 0 |
| **C** [`twoEdgesLarger`](EvenForest/Prelim.lean#L244) | 0 | 0 |
| **C** [`twoEdgeClassification`](EvenForest/Main.lean#L13) | 0 | 0 |
| **C** [`noEdgeLower`](EvenForest/Cycles.lean#L23) | 0 | 0 |
| **C** [`isolatedLower`](EvenForest/Main.lean#L7) | 0 | 0 |
| **C** [`forceLongPath`](EvenForest/LongPath.lean#L85) | 0 | 0 |
| **C** [`forceD`](EvenForest/LongPath.lean#L826) | 0 | 0 |
| **C** [`isolatedPropagation`](EvenForest/LongPath.lean#L873) | 0 | 0 |
| **C** [`isolatedSpanning`](EvenForest/Spanning.lean#L1238) | 0 | 0 |
| **C** [`pairStep`](EvenForest/Pairs.lean#L103) | 0 | 0 |
| **C** [`pathStep`](EvenForest/Appendix.lean#L392) | 0 | 0 |
| **C** [`ore`](EvenForest/Bounds.lean#L1880) | 0 | 0 |
| **C** [`longCycleGivesD`](EvenForest/Blocks.lean#L1335) | 0 | 0 |
| **C** [`pathLower`](EvenForest/PathBase.lean#L108) | 0 | 0 |
| **C** [`inductionConnected`](EvenForest/Appendix.lean#L13) | 0 | 0 |
| **C** [`yuanEvenPath`](EvenForest/Appendix.lean#L413) | 0 | 0 |
| **C** [`splitLongPath`](EvenForest/LongPath.lean#L665) | 0 | 0 |
| **C** [`twoPaths`](EvenForest/Pairs.lean#L870) | 0 | 0 |
| **C** [`spanningD`](EvenForest/Spanning.lean#L1185) | 0 | 0 |
| **C** [`nonspanningD`](EvenForest/Blocks.lean#L1795) | 0 | 0 |
| **C** [`isolatedForest`](EvenForest/Blocks.lean#L1810) | 0 | 0 |
| **C** [`antiRamsey_no_isolated_edge`](EvenForest/Main.lean#L22) | 0 | 0 |
| **C** [`antiRamsey_has_isolated_edge`](EvenForest/Main.lean#L33) | 0 | 0 |
| **C** [`classification`](EvenForest/Main.lean#L56) | 0 | 0 |
| **C** [`antiRamsey_even_linear_forest`](EvenForest/Main.lean#L41) | 0 | 0 |

### Supporting proofs

The finite lists and color palette arguments are in [Finite](EvenForest/Finite.lean).
[Deletion](EvenForest/Deletion.lean) handles vertex relabeling and color loss.
[Packing](EvenForest/Packing.lean) supplies the reductions. [Counting](EvenForest/Counting.lean)
and [Lower](EvenForest/Lower.lean) contain the constructions and cardinality arguments.
[PathTools](EvenForest/PathTools.lean), [Connectivity](EvenForest/Connectivity.lean)
and [Dirac](EvenForest/Dirac.lean) prove the component and long-path machinery.
[Positions](EvenForest/Positions.lean) treats insertion and the exact alternating
positions. [Outside](EvenForest/Outside.lean) proves the attachment and insertion
bounds shared by Lemma 3.5 and Appendix A. [RimTools](EvenForest/RimTools.lean) opens and rotates cycles.
[Joining](EvenForest/Joining.lean) implements the appendix's middle-vertex exchange.

### Proof choices

For (3.2), `thinToRainbow` repeatedly removes an edge while preserving
the partition inequalities. Two indispensable edges of one color would force
incompatible tight partitions by `uncrossPartitions`. The resulting rainbow graph
has a spanning forest by `spanningParts`. Neither this proof nor the spanning
criterion uses `suzukiForest`. The converse link is proved in
[`suzukiForest`](EvenForest/Inputs.lean#L31). Deleting the crossing colors of a tight partition
leaves each class connected by its internal representative. Conversely, deleting
any color set removes every color crossing the resulting component partition.
The two inequalities give the exact defect, including the empty host.

The direct arguments for `fklvDense` and
`fklvLift` live in [Bounds](EvenForest/Bounds.lean).
The [FKSS proof](EvenForest/FKSS/Bound.lean) counts edges after removing
the colors of an `(m-1)`-matching. The strict hypothesis `2*m < n` supplies
three free vertices. The induction starts from `twoEdgesLarger`.
The proof of `fangTwoFours` in [Pairs](EvenForest/Pairs.lean) uses rainbow
matchings on eight and nine vertices and vertex deletion thereafter.
The matching orientation argument uses conditional expectations. The non-Hamiltonian directed-path
case counts by deletion and cycle insertion. The spanning reduction only needs lower
bounds on the matching number, proved directly with the triple and linear colorings.
The closed form `arcThreshold` also checks. The [perfect matching proof](EvenForest/HY.lean)
adapts Haas and Young (2012), §§2–3, including a kernel-checked finite case.
[Vines](EvenForest/Vines.lean) proves two disjoint links and Kopylov's path-to-cycle
lemma. [Bounds](EvenForest/Bounds.lean) proves Kopylov’s bound by saturation and
disintegration, then derives Woodall and Faudree–Schelp. The small cases for cycles use direct partition and circumference bounds,
so the main theorem no longer requires the general `cycleFormula`.
Both three-clique cases use a common rainbow path construction.

[CycleGroups](EvenForest/CycleGroups.lean#L160) gives the lower bound by grouping vertices.
[CycleUpper](EvenForest/CycleUpper.lean#L209) proves the upper bound by induction on
the host order. It uses a separate triangle case and splits larger cycle lengths into
short and long host ranges. The [bridge argument](EvenForest/CycleBridge.lean#L184)
controls the colors lost when restoring deleted vertices. The two bounds give
[`exactValue`](EvenForest/CycleUpper.lean#L228), and [division with remainder](EvenForest/CycleGroups.lean#L186)
recovers the stated formula. The forcing threshold in
[Montellano-Ballesteros and Neumann-Lara](https://doi.org/10.1007/s00373-005-0619-y)
is one more than the maximum-avoiding value used here.

### Odd FKLV stability

[Stability](EvenForest/Stability.lean) proves the full odd-order input used
in §3.1 and Appendix A. It uses the original edge threshold and both alternatives.
For `k = 2*t+1`, [StabilityTools](EvenForest/StabilityTools.lean) proves the
degree alternative on `k` vertices. If there are two sufficiently low-degree
vertices, deleting them leaves a set of order `2*t-1` with enough edges to
force a nonempty core. For larger orders, contracting a suitable edge at a
vertex of degree below `t` preserves the bound on the edges outside such a set
(`contractLoss`). The other induction outcome lifts a dense bipartite subgraph
through the contraction. At minimum degree at least `t`,
[DiracEquality](EvenForest/DiracEquality.lean) analyzes crossings on a longest
path and proves the dense bipartite alternative under the edge hypothesis.
Finally `stableCore` uses saturation and disintegration to obtain the
clique alternative, and `stableDense` handles the bipartite alternative.

### Reproducing the checks

Run `lake build`, `lake env lean Check.lean` and
`lake env leanchecker --fresh -v EvenForest` in a clean checkout.
[Check.lean](Check.lean) imports `EvenForest`, confirms each project module
is present and checks every declaration against the transitive axiom
allowlist. The permitted names are `propext`, `Classical.choice` and
`Quot.sound`. The [verification details](THEOREM.md#scope-and-evidence)
give the exact commit and results.
