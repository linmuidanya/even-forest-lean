# Manuscript coverage

The reference is the 39-page **Disjoint-Even-Order-Paths.tex**, saved version 4 (2026-12-16),
titled *Anti-Ramsey Numbers of Disjoint Even-Order Paths*. The saved release and readback
TeX files agree. SHA-256 is `aed9603132a9f00110f06a85278977e4da818e6952430facf968bc0415e775a4`.
The corresponding 39-page PDF readback has SHA-256
`64b9c45732ab9d178e0b0059137d5c66899c722bdab20bc01162b28c0d7bf309`.
The older 22-page EJC v7 and arXiv v5 have different outlines. All numbering and line
ranges below use v4. No submission portal files were checked.

## How to read the map

Each link goes to an admitted theorem. Within a row the steps run in source or dependency
order. The last column records the intended mathematical dependencies. Since every theorem
has body `by sorry`, Lean checks its type and cannot certify those dependencies yet.
Rows marked **External** identify the 18 cited inputs. The other 181 statements include
internal reconstructions of Ghalavand's spanning argument and Yuan's even-path result.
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

## Admission ledger

| v4 location and TeX lines | Lean declarations in namespace `EvenForest` | Inputs and argument |
|---|---|---|
| **Prelim** | | |
| §1.1, §1.3 · 519–522, 564 | [`monotoneAR`](EvenForest/Prelim.lean#L26), [`mergeColors`](EvenForest/Prelim.lean#L29), [`threshold`](EvenForest/Prelim.lean#L32) | Maximum over feasible counts and subgraph containment |
| §1.3 · 564, 1011–1018 | [`extendRainbow`](EvenForest/Prelim.lean#L35), [`repSize`](EvenForest/Prelim.lean#L37), [`exchange`](EvenForest/Prelim.lean#L39), [`repCopy`](EvenForest/Prelim.lean#L41), [`deletionLoss`](EvenForest/Prelim.lean#L43), [`deletionBound`](EvenForest/Prelim.lean#L45), [`deletionMin`](EvenForest/Prelim.lean#L48) | Extend a rainbow graph, count representative edges, restrict the host after deletion |
| §1.1 (1.1), §1.3 (1.2) · 524–528, 589–600 | [`matchingSpanning`](EvenForest/Prelim.lean#L52), [`matchingNonspanning`](EvenForest/Prelim.lean#L55) | External CLT, FKSS and HY |
| §1.1 · 529–536 | [`oppositePairConstruction`](EvenForest/Prelim.lean#L63), [`twoEdgesAvoidance`](EvenForest/Prelim.lean#L65), [`twoEdgesFour`](EvenForest/Prelim.lean#L68), [`twoEdgesLarger`](EvenForest/Prelim.lean#L70), [`matchingBranches`](EvenForest/Prelim.lean#L72), [`antiRamsey_matching`](EvenForest/Prelim.lean#L75) | Opposite pairs, common disjoint edge, both matching formulas |
| §1.3 · 566–589, 673–690, 723–736 | [`sandwich`](EvenForest/Prelim.lean#L79), [`splitExists`](EvenForest/Prelim.lean#L82), [`concatenate`](EvenForest/Prelim.lean#L85), [`reserveEdge`](EvenForest/Prelim.lean#L87), [`onlyTwoEdges`](EvenForest/Prelim.lean#L90), [`onlyTwoFours`](EvenForest/Prelim.lean#L92) | Matching inclusion, path concatenation and component order sums |
| §1.3 and §3 · 690, 986 | [`fangTwoFours`](EvenForest/Prelim.lean#L96) | External FGLX Thm 10 |
| §2.1 Lemma 2.1 · 799–821 | [`cliqueKConstruction`](EvenForest/Prelim.lean#L107), [`cliqueKLower`](EvenForest/Prelim.lean#L111) | Clique coloring on 2m−3 vertices |
| §2.1 Lemma 2.2 · 824–847 | [`cliqueCConstruction`](EvenForest/Prelim.lean#L114), [`cliqueCLower`](EvenForest/Prelim.lean#L118) | Clique coloring on 2m−2 vertices, no component of order 1 or 2 |
| §2.2 Lemma 2.3 · 853–890 | [`linearConstruction`](EvenForest/Prelim.lean#L122), [`linearLower`](EvenForest/Prelim.lean#L126) | Linear coloring and the perfect matching from sandwich |
| §2.2 Corollary 2.4 · 893–917 | [`pairLower`](EvenForest/Prelim.lean#L129) | cliqueCLower and linearLower |
| §1.3 (1.4) · 629–667, 703–715 | [`crossover`](EvenForest/Prelim.lean#L136), [`baseGap`](EvenForest/Prelim.lean#L139), [`linearStep`](EvenForest/Prelim.lean#L143) | K, C, L, pairStart and parity arithmetic |
| **Inputs** | | |
| §3.1 (3.3), (3.4) · 1134–1150 | [`kopylovCycle`](EvenForest/Inputs.lean#L14), [`fklvStability`](EvenForest/Inputs.lean#L18) | External Kopylov and FKLV Thm 2.3, odd stability threshold |
| App. A · 2091–2095, 2117 | [`fklvDense`](EvenForest/Inputs.lean#L23), [`fklvLift`](EvenForest/Inputs.lean#L27) | External FKLV Lemmas 4.6 and 3.1 for odd k |
| §3.1 · 1191–1198, 1267–1275, 1354–1361 | [`cycleFormula`](EvenForest/Inputs.lean#L34), [`woodall`](EvenForest/Inputs.lean#L37), [`faudreeSchelp`](EvenForest/Inputs.lean#L40) | External Cycle, Woodall and FS/Kop |
| §4.1 · 1677, 1710–1713, 1783–1787, 1841 | [`egPath`](EvenForest/Inputs.lean#L44), [`egCycle`](EvenForest/Inputs.lean#L47), [`connectedPathBound`](EvenForest/Inputs.lean#L50), [`ore`](EvenForest/Inputs.lean#L54) | External Erdős–Gallai via FKLV 1.1–1.2, Kop/BGLS and Ore |
| App. A · 2149 | [`hall`](EvenForest/Inputs.lean#L59) | External Hall |
| §3.1 (3.2) · 1081–1085, 1228 | [`suzukiForest`](EvenForest/Inputs.lean#L80), [`partitionFormula`](EvenForest/Inputs.lean#L82), [`spanningCriterion`](EvenForest/Inputs.lean#L86) | External SuzukiForest, Edmonds specialization and AA/Suzuki criterion |
| §3.1 · 1087–1090 | [`tightPartition`](EvenForest/Inputs.lean#L95), [`badPartition`](EvenForest/Inputs.lean#L100) | partitionFormula, tightness of the internal and crossing counts |
| **LongPath** | | |
| §3.2 Lemma 3.4 · 1383–1406 | [`maximizeComponent`](EvenForest/LongPath.lean#L17), [`noSmallBridge`](EvenForest/LongPath.lean#L20), [`largeComponent`](EvenForest/LongPath.lean#L24), [`longestInComponent`](EvenForest/LongPath.lean#L27), [`forceLongPath`](EvenForest/LongPath.lean#L32) | Maximize component order, exclude bridges, exchange and close a longest path |
| §3.2 · 1415–1446 | [`outsidePositions`](EvenForest/LongPath.lean#L42), [`singletonComplete`](EvenForest/LongPath.lean#L46), [`completeCrossPath`](EvenForest/LongPath.lean#L50) | forceLongPath, endpoint degree equality and one host edge |
| §3.2 · 1448–1460 | [`insertOutside`](EvenForest/LongPath.lean#L59), [`balancedWings`](EvenForest/LongPath.lean#L62), [`wingsPair`](EvenForest/LongPath.lean#L66) | outsidePositions, insertion and equal halves |
| §3.2 Lemma 3.5 · 1409–1461 | [`splitLongPath`](EvenForest/LongPath.lean#L70) | forceLongPath and both outside-path alternatives |
| §4.2 Lemma 4.2 · 1963–1991 | [`reservePositions`](EvenForest/LongPath.lean#L74), [`replaceOddEndpoint`](EvenForest/LongPath.lean#L79), [`forceD`](EvenForest/LongPath.lean#L86) | forceLongPath, reserve a host edge and replace one odd position |
| **PathBase** | | |
| App. A · 2008–2012 | [`pathConstruction`](EvenForest/PathBase.lean#L24), [`pathLower`](EvenForest/PathBase.lean#L28) | cliqueCLower and a two-color complement |
| App. A · 2024–2031 | [`incidentChoice`](EvenForest/PathBase.lean#L35), [`denseCorePath`](EvenForest/PathBase.lean#L40), [`balancedCycle`](EvenForest/PathBase.lean#L43), [`nearBipartitePath`](EvenForest/PathBase.lean#L47) | incidentChoice, Ore and balanced bipartite closure |
| App. A · 2034–2083 | [`pathPartRange`](EvenForest/PathBase.lean#L63), [`fullPathPart`](EvenForest/PathBase.lean#L67), [`longestThreeStar`](EvenForest/PathBase.lean#L74), [`shorterPathPart`](EvenForest/PathBase.lean#L78), [`pathConnected`](EvenForest/PathBase.lean#L82) | badPartition, egPath, denseCorePath, connectedPathBound and the star case |
| App. A · 2086–2087 | [`sixClosure`](EvenForest/PathBase.lean#L89), [`sixLowFour`](EvenForest/PathBase.lean#L93), [`pathSix`](EvenForest/PathBase.lean#L97) | pathConnected, maximal extension, denseCorePath and the four low degrees |
| App. A · 2090–2109 | [`coneBound`](EvenForest/PathBase.lean#L102), [`coneBipartite`](EvenForest/PathBase.lean#L107), [`strictStability`](EvenForest/PathBase.lean#L111), [`onlyEquality`](EvenForest/PathBase.lean#L116) | Universal vertex, fklvStability, fklvDense and both configurations |
| App. A · 2112–2133 | [`afterContraction`](EvenForest/PathBase.lean#L121), [`contractionLeaves`](EvenForest/PathBase.lean#L128), [`secondContraction`](EvenForest/PathBase.lean#L133), [`triangleLower`](EvenForest/PathBase.lean#L138), [`allCommon`](EvenForest/PathBase.lean#L141) | Contract a thin edge, fklvStability, fklvDense, fklvLift, second contraction and exchange |
| **Equality** | | |
| App. A · 2135–2147 | [`lowStructure`](EvenForest/Equality.lean#L25) | allCommon and the equality color count |
| App. A · 2149–2153 | [`gapSelection`](EvenForest/Equality.lean#L49), [`hallAssembly`](EvenForest/Equality.lean#L53) | Hall on common choices in consecutive gaps |
| App. A · 2155–2161 | [`fourObstruction`](EvenForest/Equality.lean#L57), [`sixNineEdges`](EvenForest/Equality.lean#L64), [`fourEdgeForest`](EvenForest/Equality.lean#L66), [`fourFinish`](EvenForest/Equality.lean#L71) | lowStructure, hallAssembly, connectedPathBound and a four-edge forest |
| App. A · 2163–2176 | [`noFourClassification`](EvenForest/Equality.lean#L82), [`matchingAssembly`](EvenForest/Equality.lean#L86), [`forkAssembly`](EvenForest/Equality.lean#L89), [`starTriangleAssembly`](EvenForest/Equality.lean#L93), [`equalityMin`](EvenForest/Equality.lean#L101) | fourFinish, matching, fork with disjoint edge, star and triangle cases, exchange and hallAssembly |
| **Appendix** | | |
| App. A · 2180–2188 | [`inductionConnected`](EvenForest/Appendix.lean#L12) | Maximizing representative and largeComponent |
| App. A · 2190–2203 | [`prescribedPositions`](EvenForest/Appendix.lean#L30), [`rotateOutside`](EvenForest/Appendix.lean#L34), [`replaceHalves`](EvenForest/Appendix.lean#L38), [`wingsPath`](EvenForest/Appendix.lean#L41), [`prependOutside`](EvenForest/Appendix.lean#L44), [`pathFinish`](EvenForest/Appendix.lean#L48) | Prescribed start, rotation, three cliques or outside singletons |
| App. A · 2014–2021, 2180–2204 | [`pathBase`](EvenForest/Appendix.lean#L52) | pathSix, pathConnected, onlyEquality, equalityMin, longestInComponent and pathFinish |
| App. A · 2180–2204 | [`pathStep`](EvenForest/Appendix.lean#L55) | deletionMin, linearStep, inductionConnected and pathFinish |
| App. A Theorem A.1 · 1999–2006 | [`yuanEvenPath`](EvenForest/Appendix.lean#L60) | Yuan's cited even case, derived here from pathLower, pathBase and pathStep |
| **Cycles** | | |
| §1.3 (1.3), §3 (3.1) · 615–628, 940–1029 | [`initialBounds`](EvenForest/Cycles.lean#L23), [`pairClique`](EvenForest/Cycles.lean#L27), [`criticalDegree`](EvenForest/Cycles.lean#L30) | sandwich, monotoneAR, cliqueCLower, linearLower, yuanEvenPath, crossover, baseGap and deletionBound |
| §3.1 Lemma 3.2 · 1092–1132 | [`unattachedComponent`](EvenForest/Cycles.lean#L35), [`noConsecutive`](EvenForest/Cycles.lean#L39), [`outsideColors`](EvenForest/Cycles.lean#L43), [`forbiddenAttachments`](EvenForest/Cycles.lean#L53), [`cycleSplitting`](EvenForest/Cycles.lean#L58) | criticalDegree, outside colors, forbidden positions and nonconsecutive neighbors |
| §3.1 odd m ≥ 11 · 1153–1189 | [`oddBlockCount`](EvenForest/Cycles.lean#L64), [`largeOddTwoConnected`](EvenForest/Cycles.lean#L69), [`criticalRim`](EvenForest/Cycles.lean#L72), [`oddObstruction`](EvenForest/Cycles.lean#L76) | Block counts, kopylovCycle, unattachedComponent and cycleSplitting |
| §3.1 odd m = 5, 7, 9 · 1191–1216 | [`cycleSmallValues`](EvenForest/Cycles.lean#L80), [`oddSevenNine`](EvenForest/Cycles.lean#L83), [`fiveDeletion`](EvenForest/Cycles.lean#L86), [`fiveMin`](EvenForest/Cycles.lean#L89) | cycleFormula, deletionLoss, extendRainbow and criticalDegree |
| §3.1 even m ≥ 8 · 1228–1293 | [`uniqueDisappearance`](EvenForest/Cycles.lean#L96), [`disappearingIncidences`](EvenForest/Cycles.lean#L103), [`threeGroupsBound`](EvenForest/Cycles.lean#L107), [`evenConnected`](EvenForest/Cycles.lean#L112), [`evenCut`](EvenForest/Cycles.lean#L115), [`evenLargeRim`](EvenForest/Cycles.lean#L119) | Disappearing colors, spanningCriterion, Woodall and criticalRim |
| §3.1 Lemma 3.3 · 1295–1340 | [`trimmedStability`](EvenForest/Cycles.lean#L127), [`alternatingBound`](EvenForest/Cycles.lean#L133), [`tenSwitch`](EvenForest/Cycles.lean#L141), [`switchRim`](EvenForest/Cycles.lean#L144), [`evenExchange`](EvenForest/Cycles.lean#L150) | cycleSplitting, fklvStability, alternating classes, tenSwitch and switchRim |
| §3.1 m = 6 · 1342–1377 | [`pathSmallValues`](EvenForest/Cycles.lean#L153), [`sixComponent`](EvenForest/Cycles.lean#L155), [`sixTen`](EvenForest/Cycles.lean#L159), [`sixEleven`](EvenForest/Cycles.lean#L162) | cycleSmallValues, criticalDegree, tenSwitch, faudreeSchelp and the components of order 10 or 11 |
| **Pairs** | | |
| §3 base · 992–1034, §3.1 | [`fiveBase`](EvenForest/Pairs.lean#L12), [`sixBase`](EvenForest/Pairs.lean#L14), [`oddBase`](EvenForest/Pairs.lean#L16), [`evenBase`](EvenForest/Pairs.lean#L19), [`pairBase`](EvenForest/Pairs.lean#L22) | Odd and even obstructions, exceptional cases, splitLongPath for m = 5, threshold and reordering |
| §3 induction · 1036–1067 | [`cheapDeletion`](EvenForest/Pairs.lean#L26), [`pairStep`](EvenForest/Pairs.lean#L29) | splitLongPath, deletionBound and linearStep |
| §3 Theorem 3.1 · 923–931 | [`twoPaths`](EvenForest/Pairs.lean#L33) | pairLower, pairClique, fangTwoFours, pairBase and pairStep |
| **Spanning** | | |
| §4.1 · 1585–1600 | [`orientMatching`](EvenForest/Spanning.lean#L31), [`arcThreshold`](EvenForest/Spanning.lean#L34) | Average endpoint orientations and matchingSpanning |
| §4.1 · 1602–1630 | [`shortDirected`](EvenForest/Spanning.lean#L37), [`directedCycleCase`](EvenForest/Spanning.lean#L41), [`directedOpenCase`](EvenForest/Spanning.lean#L45), [`missingArcStar`](EvenForest/Spanning.lean#L50), [`directedEqualityCase`](EvenForest/Spanning.lean#L55), [`directedBound`](EvenForest/Spanning.lean#L59) | Short directed paths, cycle and open cases, common head or tail at equality |
| §4.1 · 1632–1639 | [`directedLift`](EvenForest/Spanning.lean#L62), [`spanningD`](EvenForest/Spanning.lean#L66) | Rainbow perfect matching, extendRainbow, orientMatching, directedBound and directedLift |
| **Blocks** | | |
| §4 · 1506–1534, §4.1 (4.1)–(4.2) · 1641–1673 | [`matchStart`](EvenForest/Blocks.lean#L19), [`dCrossover`](EvenForest/Blocks.lean#L23), [`hostRange`](EvenForest/Blocks.lean#L27), [`firstHosts`](EvenForest/Blocks.lean#L31), [`earlyColors`](EvenForest/Blocks.lean#L36) | Both matching formulas and exact doubled threshold |
| §4.1 · 1675–1677 | [`chooseOutside`](EvenForest/Blocks.lean#L44), [`openHamilton`](EvenForest/Blocks.lean#L47) | Disjoint host edges, discard both colors and Ore |
| §4.1 (4.3) · 1680–1717 | [`partsCount`](EvenForest/Blocks.lean#L62), [`largePart`](EvenForest/Blocks.lean#L69), [`joinParts`](EvenForest/Blocks.lean#L72) | badPartition, largest part counting and egPath |
| §4.1 · 1719–1757 | [`smallPartPaths`](EvenForest/Blocks.lean#L76), [`exactPartHamilton`](EvenForest/Blocks.lean#L80), [`exactPartFinish`](EvenForest/Blocks.lean#L83) | largePart, joinParts, egPath, Ore, chooseOutside and openHamilton |
| §4.1 · 1759–1827 | [`biggerPartRange`](EvenForest/Blocks.lean#L87), [`biggerPartBounds`](EvenForest/Blocks.lean#L92), [`earlyConnected`](EvenForest/Blocks.lean#L96) | Previous part cases, egPath and connectedPathBound |
| §4.1 (4.4) · 1830–1864 | [`blockAttachment`](EvenForest/Blocks.lean#L108), [`outsideSearch`](EvenForest/Blocks.lean#L113), [`longCycleGivesD`](EvenForest/Blocks.lean#L119), [`getBlock`](EvenForest/Blocks.lean#L123), [`longestBlock`](EvenForest/Blocks.lean#L134), [`circumferenceLower`](EvenForest/Blocks.lean#L138) | Longest cycle block, unique attachment, depth-first search, egCycle and earlyColors |
| §4.1 · 1866–1907 | [`largerBlockGap`](EvenForest/Blocks.lean#L145), [`largerBlock`](EvenForest/Blocks.lean#L148) | longestBlock, circumferenceLower, kopylovCycle and largerBlockGap |
| §4.1 · 1909–1934 | [`shortBlockEstimate`](EvenForest/Blocks.lean#L154), [`shortBlockGap`](EvenForest/Blocks.lean#L158) | longestBlock, hostRange, convex estimate including m = 7, 8 |
| §4.1 · 1936–1958 | [`fullBlock`](EvenForest/Blocks.lean#L161), [`earlyD`](EvenForest/Blocks.lean#L165), [`throughFirst`](EvenForest/Blocks.lean#L167), [`baseD`](EvenForest/Blocks.lean#L170) | chooseOutside, openHamilton, earlyConnected, all three block cases, spanningD and matchStart |
| §4 · 1547–1567, §4.2 | [`stepD`](EvenForest/Blocks.lean#L172), [`nonspanningD`](EvenForest/Blocks.lean#L175) | throughFirst, baseD, deletionMin, linearStep and forceD |
| §4 Theorem 4.1 · 1467–1497 | [`oneEdgeCase`](EvenForest/Blocks.lean#L179), [`isolatedForest`](EvenForest/Blocks.lean#L182) | m = 1, identity at m = 2, sandwich, reserveEdge, monotoneAR, spanningD and nonspanningD |
| **EvenForest** | | |
| §1.2 Theorem 1.1 · 550–559, 784–786 | [`antiRamsey_no_isolated_edge`](EvenForest.lean#L8), [`antiRamsey_has_isolated_edge`](EvenForest.lean#L15), [`antiRamsey_even_linear_forest`](EvenForest.lean#L22), [`classification`](EvenForest.lean#L30) | splitExists, concatenate, monotoneAR, cliqueCLower, linearLower, twoPaths, isolatedForest and antiRamsey_matching |
