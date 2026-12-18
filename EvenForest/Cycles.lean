import EvenForest.Appendix
import EvenForest.RimTools

namespace EvenForest

open Classical
noncomputable section
variable {n m : Nat}

/- §3.1. Normalize a ≤ b after the interchange in line 1092. -/
variable {a b : Nat} {c : Coloring n} {G : Graph n} {P : WalkList n}

def critical (c : Coloring n) (a b m : Nat) :=
  2 ≤ a ∧ a ≤ b ∧ a+b = m ∧ 5 ≤ m ∧ n = pairStart m ∧
  UsesColors c = L m n + 1 ∧ avoids c (pair a b)
def rim (G : Graph n) (P : WalkList n) (m : Nat) :=
  cycleOn G (allV n) P ∧ P.length = 2*m-2
def attached (G : Graph n) (P : WalkList n) :=
  ∀ x, x ∉ P → ∃ y ∈ P, adj G x y
def attachedRep (c : Coloring n) (m : Nat) :=
  ∃ G P, rep c G ∧ rim G P m ∧ attached G P

theorem noEdgeLower {F : List Nat} (hf : IsEvenLinearForest F) (hs : F.sum = 2*m)
    (hn : 2*m ≤ n) (h2 : 2 ∉ F) : max (C m) (L m n) ≤ antiRamsey n F := by
  obtain ⟨a,b,ha,hb,hab,_⟩ := splitExists hf hs h2
  exact Nat.max_le.mpr ⟨cliqueCLower (by omega) hn hs (fun i hi => by
    have := fourMin hf.2 h2 i hi;omega),linearLower (by omega) hn hs hf.2⟩

theorem pairSub (ha : 2 ≤ a) (hb : 2 ≤ b) (hs : a+b = m) :
    contained (pair a b) [2*m] :=
  (sandwich (by simp [allEven,pair];omega) (m := m) (by simp [pair];omega)).2

-- (1.3) and (3.1), then lines 957–1029. This uses only the pre-critical range.
theorem initialBounds {F : List Nat} (hf : IsEvenLinearForest F) (hs : F.sum = 2*m)
    (hn : 2*m ≤ n) (h2 : 2 ∉ F) :
    max (C m) (L m n) ≤ antiRamsey n F ∧ antiRamsey n F ≤ max (C m) (L m n+1) := by
  obtain ⟨a,b,ha,hb,hab,_⟩ := splitExists hf hs h2
  refine ⟨noEdgeLower hf hs hn h2,?_⟩
  rw [← yuanEvenPath (by omega) hn]
  exact monotoneAR (sandwich hf.2 hs).2 (by simpa)

theorem pairClique (ha : 2 ≤ a) (hb : 2 ≤ b) (hs : a+b = m) (hn : 2*m ≤ n)
    (hl : n < pairStart m) : antiRamsey n (pair a b) = C m := by
  have hm : 4 ≤ m := by omega
  have hu : L m n < C m := by
    have := crossover hm hn;omega
  have h := initialBounds (F := pair a b) (by simp [IsEvenLinearForest,pair];omega)
    (by simp [pair];omega) hn (by simp [pair];omega)
  omega

theorem criticalDegree (hc : critical c a b m) :
    antiRamsey (n-1) (pair a b) = C m ∧ (∀ v, baseDegree m ≤ lose c v) ∧
    everyMin c (baseDegree m) ∧ ∀ G, rep c G → ¬ hasPath G (allV n) (2*m) := by
  obtain ⟨ha,hb,hs,hm,he,hq,hf⟩ := hc
  have hg := baseGap (m := m) (by omega)
  have hp := pairClique ha (by omega) hs (n := n-1) (by omega) (by omega)
  have h : UsesColors c = C m + baseDegree m := by rw [hq,he,hg.2.1]
  refine ⟨hp,fun v => ?_,fun G hr => ?_,fun G hr hg => ?_⟩
  · have := deletionBound hf v;omega
  · have := deletionMin hf G hr;omega
  exact hf (rainbowContain (pairSub ha (by omega) hs) (repCopy hr (copyPath hg)))

-- Lines 1092–1132.
theorem unattachedComponent (hp : rim G P m) (hf : ¬ hasPath G (allV n) (2*m))
    {x : Fin n} (hx : x ∉ P) (hno : ¬ ∃ y ∈ P, adj G x y) :
    ∃ B, component G (allV n) B ∧ B x ∧ apart B (verts P) ∧ minDeg G + 1 ≤ card B := by
  obtain ⟨B,hb,hx'⟩ := componentAt G (S := allV n) (x := x) trivial
  let T : VSet n := fun v => v ∉ P ∧ ¬ ∃ y ∈ P, adj G v y
  have h : inside B T := by
    apply propagate hb.2.1 hx' (show T x from ⟨hx,hno⟩)
    intro i j hi _ _ ha
    have hj : j ∉ P := fun hm => hi.2 ⟨_,hm,ha⟩
    refine ⟨hj,?_⟩
    rintro ⟨z,hz,hz'⟩
    have hh := attachTwice hp.1 hi.1 hj hz ha hz'
    have hl := hp.2
    have := hp.1.1
    rw [show P.length+2 = 2*m by omega] at hh
    exact hf hh
  refine ⟨B,hb,hx',fun v hv => (h _ hv).1,?_⟩
  have hd : card (neighbors G x) < card B :=
    cardStrict (fun v hv => hb.2.2 _ _ hx' trivial hv) hx' (fun ha => adjNe ha rfl)
  have : minDeg G ≤ card (neighbors G x) := minAt G x
  omega

theorem noConsecutive (hc : critical c a b m) (hr : rep c G)
    (hp : rim G P m) (ha : attached G P) :
    ∀ x, x ∉ P → ∀ e, cycleGraph P e → ¬ (adj G x e.val.1 ∧ adj G x e.val.2) := by
  rintro x hx e he ⟨h1,h2⟩
  obtain ⟨Q,hq,hperm⟩ := insertCycle hp.1 hx he h1 h2
  have hm := hc.2.2.2.1
  have hn := hc.2.2.2.2.1
  have hl := (baseGap (m := m) (by omega)).1
  have hs := cardOutside (verts Q)
  rw [cardList hq.2.1,← hperm.length_eq,List.length_cons,hp.2] at hs
  obtain ⟨v,hv⟩ := cardPos (S := outside (verts Q)) (by omega)
  obtain ⟨y,hy,ha'⟩ := ha v (fun h => hv (hperm.mem_iff.mp (List.mem_cons_of_mem _ h)))
  obtain ⟨T,ht,he',hh⟩ := cycleStart hq (hperm.mem_iff.mp (List.mem_cons_of_mem _ hy))
  have h := pathPrepend ht hh ha' trivial (fun h => hv (he'.mem_iff.mpr h))
  apply (criticalDegree hc).2.2.2 _ hr
  exact ⟨_,h,by rw [List.length_cons,← he'.length_eq,← hperm.length_eq,List.length_cons,hp.2];omega⟩

theorem twoNeighbors {x z : Fin n} (hd : 2 ≤ deg G x) : ∃ w, adj G x w ∧ w ≠ z := by
  apply Classical.byContradiction
  intro h
  have hs : deg G x ≤ 1 := lenSubset (distinctVertices (neighbors G x)) (r := [z])
    fun w hw => List.mem_singleton.mpr (Classical.byContradiction
      fun hn => h ⟨_,vertexMem.mp hw,hn⟩)
  omega

theorem outsideColors (hc : critical c a b m) (hr : rep c G) (hp : rim G P m)
    (ha : attached G P) (hd : baseDegree m ≤ minDeg G) :
    independent G (outside (verts P)) ∧
    ∀ e, endsIn (outside (verts P)) e → c e ∈ colors c (cycleGraph P) := by
  have ha' := hc.1
  have hb := hc.2.1
  have hs := hc.2.2.1
  have hm := hc.2.2.2.1
  have hf := hc.2.2.2.2.2.2
  have hno (R : Graph n) (hR : rep c R) (hP : cycleOn R (allV n) P)
      (e : Edge n) (he : endsIn (outside (verts P)) e) (heg : R e)
      (z : Fin n) (hz : z ∈ P) (ha : adj R e.val.1 z) : False := by
    have ht := attachTwice hP he.2 he.1 hz (adjSym (edgeAdj heg)) ha
    rw [hp.2,show 2*m-2+2 = 2*m by omega] at ht
    exact hf (rainbowContain (pairSub ha' (by omega) hs) (repCopy hR (copyPath ht)))
  have hi : independent G (outside (verts P)) := by
    intro e he hg
    obtain ⟨z,hz,had⟩ := ha _ he.1
    exact hno G hr hp.1 e he hg z hz had
  refine ⟨hi,?_⟩
  intro e he
  apply Classical.byContradiction
  intro hn
  have hP : cycleOn (swapIn c G e) (allV n) P := by
    refine ⟨hp.1.1,hp.1.2.1,hp.1.2.2.1,?_⟩
    intro f h
    exact Or.inr ⟨hp.1.2.2.2 f h,fun eq => hn ((memColors _).mpr ⟨f,h,eq⟩)⟩
  have aux := hno _ (exchange hr e) hP e he (Or.inl rfl)
  obtain ⟨z,hz,f,hf',hg⟩ := ha _ he.1
  by_cases h : c f = c e
  · have hdeg : 2 ≤ deg G e.val.1 := by
      have := minAt G e.val.1
      unfold baseDegree at hd
      split at hd <;> omega
    obtain ⟨w,⟨g,hw,hg'⟩,hnw⟩ := twoNeighbors (z := z) hdeg
    have hmem : w ∈ P := by
      apply Classical.byContradiction
      intro h'
      apply hi g _ hg'
      have := pairVertices hw
      have hx : e.val.1 ∉ P := he.1
      unfold endsIn outside verts
      grind
    apply aux w hmem
    refine ⟨g,hw,Or.inr ⟨hg',?_⟩⟩
    intro eq
    have heq := repInject hr.1 hg' hg (eq.trans h.symm)
    subst g
    have := pairVertices hw
    have := pairVertices hf'
    grind
  exact aux z hz ⟨f,hf',Or.inr ⟨hg,h⟩⟩

-- Cyclic numbering here starts at 0, unlike the path numbering.
def markedRim (c : Coloring n) (P : WalkList n) (x y : Fin n) :=
  x ∉ P ∧ y ∉ P ∧ x ≠ y ∧ ∃ u v i, P[0]? = some u ∧ P[1]? = some v ∧
    hostColor c x y i ∧ hostColor c u v i

theorem forbiddenAttachments (hc : critical c a b m) (hr : rep c G) (hp : rim G P m)
    {x y : Fin n} (hxy : markedRim c P x y) :
    ∀ i ∈ [0,1,2*a-2,2*a+1], ∀ v, P[i]? = some v → ¬ adj G x v := by sorry

-- Lemma 3.2, lem-cycle-attachments. Last clause quantifies over K_n.
theorem cycleSplitting (hc : critical c a b m) (hr : rep c G)
    (hp : rim G P m) (ha : attached G P) :
    independent G (outside (verts P)) ∧ (∀ x, x ∉ P → deg G x ≤ m-3) ∧
    ∀ e, endsIn (outside (verts P)) e → c e ∈ colors c (cycleGraph P) := by sorry

-- Odd m ≥ 11. Lines 1164–1189.
theorem oddBlockCount (hc : critical c a b m) (ho : m%2 = 1) (hm : 11 ≤ m)
    (hr : rep c G) (hd : m-2 ≤ minDeg G) (hcut : ¬ twoConnected G (allV n)) :
    (∀ B, isBlock G B → card B ≤ n-m+2) ∧
    size G ≤ chooseTwo (n-m+2) + chooseTwo (m-1) := by sorry

theorem oddCountGap (ho : m%2 = 1) (hm : 11 ≤ m) (he : n = pairStart m) :
    chooseTwo (n-m+2) + chooseTwo (m-1) < L m n + 1 := by
  let t := (m-11)/2
  unfold pairStart at he
  have h := linearIdentity (m := m) (n := n) (by omega) (by omega)
  have ha := twiceChoose (n-m+2)
  have hb := twiceChoose (m-1)
  rw [show n-m+2 = 3*t+18 by omega] at ha ⊢
  rw [show m-1 = 2*t+10 by omega] at hb h ⊢
  rw [show m-2 = 2*t+9 by omega,show n = 5*t+27 by omega] at h
  grind

theorem evenCountGap (he : m%2 = 0) (hm : 8 ≤ m) (hn : n = pairStart m) :
    chooseTwo (3*m/2-1) + 2*chooseTwo (m/2) + n-2 < L m n+1 ∧
    chooseTwo (3*m/2) + chooseTwo m < L m n+1 := by
  let t := (m-8)/2
  unfold pairStart at hn
  have h := linearIdentity (m := m) (n := n) (by omega) (by omega)
  have ha := twiceChoose (3*m/2-1)
  have hb := twiceChoose (m/2)
  have hc := twiceChoose (3*m/2)
  have hd := twiceChoose m
  have he' := twiceChoose (m-1)
  rw [show 3*m/2-1 = 3*t+11 by omega] at ha ⊢
  rw [show 3*m/2 = 3*t+12 by omega] at hc ⊢
  rw [show m/2 = t+4 by omega] at hb ⊢
  rw [show m-1 = 2*t+7 by omega] at he' h
  rw [show m-2 = 2*t+6 by omega] at h
  rw [show m = 2*t+8 by omega] at hd h ⊢
  rw [show n = 5*t+19 by omega] at h ⊢
  grind

theorem largeOddTwoConnected (hc : critical c a b m) (ho : m%2 = 1) (hm : 11 ≤ m)
    (hr : rep c G) : twoConnected G (allV n) := by
  apply Classical.byContradiction
  intro h
  have hd := (criticalDegree hc).2.2.1 G hr
  simp [baseDegree,ho] at hd
  have hle := (oddBlockCount hc ho hm hr (by omega) h).2
  rw [repSize hr,hc.2.2.2.2.2.1] at hle
  exact Nat.not_le_of_gt (oddCountGap ho hm hc.2.2.2.2.1) hle

theorem criticalRim (hc : critical c a b m) (hr : rep c G) (ht : twoConnected G (allV n))
    (hm : (m%2 = 1 ∧ 11 ≤ m) ∨ (m%2 = 0 ∧ 8 ≤ m)) :
    ∃ P, rim G P m ∧ attached G P := by sorry

theorem oddObstruction (hc : critical c a b m) (ho : m%2 = 1) :
    ¬ attachedRep c m := by
  rintro ⟨G,P,hr,hp,ha⟩
  have hd := (criticalDegree hc).2.2.1 G hr
  simp [baseDegree,ho] at hd
  have hm := hc.2.2.2.1
  have hn := hc.2.2.2.2.1
  have hl := (baseGap (m := m) (by omega)).1
  have hs := cardOutside (verts P)
  rw [cardList hp.1.2.1,hp.2] at hs
  obtain ⟨x,hx⟩ := cardPos (S := outside (verts P)) (by omega)
  have := (cycleSplitting hc hr hp ha).2.1 x hx
  have := minAt G x
  omega

-- Exceptional orders, lines 1191–1216 and 1342–1377.
theorem cycleSmallValues :
    cycleAR 11 8 = 28 ∧ cycleAR 14 10 = 47 ∧ cycleAR 17 12 = 71 ∧ cycleAR 22 16 = 127 := by
  constructor
  · rw [cycleFormula (q := 1) (r := 4) (by decide) (by decide) (by decide) (by decide)];decide
  constructor
  · rw [cycleFormula (q := 1) (r := 5) (by decide) (by decide) (by decide) (by decide)];decide
  constructor
  · rw [cycleFormula (q := 1) (r := 6) (by decide) (by decide) (by decide) (by decide)];decide
  rw [cycleFormula (q := 1) (r := 7) (by decide) (by decide) (by decide) (by decide)]
  decide

theorem oddSevenNine (hc : critical c a b m) (hm : m = 7 ∨ m = 9) :
    attachedRep c m := by sorry

theorem fiveDeletion (hc : critical c a b 5) (hl : ∃ v, 29 ≤ UsesColors c - lose c v) :
    attachedRep c 5 ∨ HasRainbowCopy c [4,6] := by sorry

theorem fiveMin (hc : critical c a b 5) (hl : ∀ v, UsesColors c - lose c v ≤ 28) :
    everyMin c 4 := by
  obtain ⟨_,_,_,_,he,hq,_⟩ := hc
  have : UsesColors c = 32 := by rw [hq,he];decide
  intro G hr
  apply minLower (by rw [he];decide)
  intro v
  have := hl v
  have := deletionLoss hr v
  omega

-- Even m ≥ 8. Lines 1228–1293.
def disappears (c : Coloring n) (i : Nat) (v : Fin n) :=
  i ∈ colors c (complete n) ∧ ∀ e, c e = i → incident e v

theorem uniqueDisappearance {i : Nat} {x y : Fin n} (hne : x ≠ y)
    (hx : disappears c i x) (hy : disappears c i y) :
    ∀ e, c e = i → e ∈ edgeBetween x y := by
  intro e he
  have ha := hx.2 e he
  have hb := hy.2 e he
  have h := e.property
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> first | contradiction | simp [edgeBetween,h,show ¬ e.val.2.val < e.val.1.val by omega]

def smallParts (P : Parts n) (m : Nat) :=
  (P.filter fun S => decide (card S ≤ m/2-1)).length

theorem disappearingIncidences (hc : critical c a b m) (he : m%2 = 0) (hm : 8 ≤ m)
    {T : Parts n} (ht : partition T) (hb : crossCount c T + 2 ≤ T.length) :
    (m/2-1)*smallParts T m ≤ 2*(T.length-2) ∧ smallParts T m + 3 ≤ T.length := by sorry

theorem threeGroupsBound (hc : critical c a b m) (he : m%2 = 0) (hm : 8 ≤ m)
    {T : Parts n} (ht : partition T) (hb : crossCount c T + 2 ≤ T.length)
    (hl : smallParts T m + 3 ≤ T.length) :
    UsesColors c ≤ chooseTwo (3*m/2-1) + 2*chooseTwo (m/2) + n-2 := by sorry

theorem evenConnected (hc : critical c a b m) (he : m%2 = 0) (hm : 8 ≤ m) :
    connectedRep c := by
  apply Classical.byContradiction
  intro h
  have hn := hc.2.2.2.2.1
  obtain ⟨T,R,hr,_,hf,_⟩ := badPartition (by unfold pairStart at hn;omega) h
  have hs := (disappearingIncidences hc he hm hr.1 hf).2
  have hu := threeGroupsBound hc he hm hr.1 hf hs
  rw [hc.2.2.2.2.2.1] at hu
  exact Nat.not_le_of_gt (evenCountGap he hm hn).1 hu

theorem evenCut (hc : critical c a b m) (he : m%2 = 0) (hm : 8 ≤ m)
    (hr : rep c G) (hg : connected G (allV n)) (hcut : ¬ twoConnected G (allV n)) :
    circBelow G (allV n) (3*m/2+1) ∧ size G ≤ chooseTwo (3*m/2) + chooseTwo m := by sorry

theorem evenLargeRim (hc : critical c a b m) (he : m%2 = 0) (hm : 8 ≤ m) :
    attachedRep c m := by
  obtain ⟨R,hr,hg⟩ := evenConnected hc he hm
  have ht : twoConnected R (allV n) := by
    apply Classical.byContradiction
    intro h
    have hu := (evenCut hc he hm hr hg h).2
    rw [repSize hr,hc.2.2.2.2.2.1] at hu
    exact Nat.not_le_of_gt (evenCountGap he hm hc.2.2.2.2.1).2 hu
  obtain ⟨P,hp,ha⟩ := criticalRim hc hr ht (Or.inr ⟨he,hm⟩)
  exact ⟨R,P,hr,hp,ha⟩

-- Lemma 3.3, lines 1295–1340. S retains all cycle vertices.
def switchPair (G : Graph n) (P : WalkList n) (i : Nat) :=
  2 ≤ i ∧ i+2 ≤ P.length ∧ ∃ u v w z, P[0]? = some u ∧ P[1]? = some v ∧
    P[i]? = some w ∧ P[i+1]? = some z ∧ adj G u w ∧ adj G v z

theorem trimmedStability (hc : critical c a b m) (he : m%2 = 0) (hm : 6 ≤ m)
    (hr : rep c G) (hp : rim G P m) (ha : attached G P)
    {x : Fin n} (hx : x ∉ P) (hd : 3 ≤ deg G x) :
    ∃ S, inside (verts P) S ∧ S x ∧ card S = n-2 ∧ twoConnected G S ∧
      stability (card S) (2*m-1) < countIn G S ∧ inH G S (2*m-1) (m-1) := by sorry

theorem alternatingBound (hc : critical c a b m) (he : m%2 = 0) (hm : 6 ≤ m)
    (hr : rep c G) (hp : rim G P m) (ha : attached G P)
    {S : VSet n} (hs : inside (verts P) S) (hh : inH G S (2*m-1) (m-1)) :
    let X := alternate P 0
    let Y := diffV (verts P) X
    (m-1)^2 + 4 ≤ size (bipart G X Y) + m/2 ∧
      ∃ i, i%2 = 1 ∧ switchPair G P i := by sorry

theorem tenSwitch (hp : rim G P 6) (hd : missing G (verts P) ≤ 5) :
    ∃ i, switchPair G P i := by sorry

theorem switchRim (hr : rep c G) (hp : rim G P m) (ha : attached G P)
    {x y : Fin n} (hxy : markedRim c P x y) (hs : ∃ i, switchPair G P i) :
    (∃ Q, rim G Q m ∧ verts Q = verts P ∧
      ∀ j, hostColor c x y j → j ∉ colors c (cycleGraph Q)) ∧
    HasRainbowCopy c [2*m] := by sorry

theorem evenExchange (hc : critical c a b m) (he : m%2 = 0) (hm : 6 ≤ m) :
    ¬ attachedRep c m := by sorry

theorem pathSmallValues : exPath 10 9 = 29 ∧ exPath 10 8 = 24 ∧ exPath 9 8 = 22 := by
  constructor
  · rw [faudreeSchelp (q := 1) (r := 2) (by decide) (by decide) (by decide)];decide
  constructor
  · rw [faudreeSchelp (q := 1) (r := 3) (by decide) (by decide) (by decide)];decide
  rw [faudreeSchelp (q := 1) (r := 2) (by decide) (by decide) (by decide)]
  decide

theorem sixComponent (hc : critical c a b 6) :
    attachedRep c 6 ∨ ∃ G P B, rep c G ∧ rim G P 6 ∧ component G (allV n) B ∧
      inside (verts P) B ∧ (card B = 10 ∨ card B = 11) := by sorry

theorem sixTen (hc : critical c a b 6) (hr : rep c G) (hp : rim G P 6)
    (hb : component G (allV n) (verts P)) : HasRainbowCopy c [12] := by sorry

theorem sixEleven (hc : critical c a b 6) (hr : rep c G)
    {B : VSet n} (hb : component G (allV n) B) (hs : card B = 11) :
    clique G (outside B) ∧ countIn G B = 45 ∧ HasRainbowCopy c [12] := by sorry

end
end EvenForest
