import EvenForest.Spanning
import EvenForest.RimTools

namespace EvenForest

open Classical
noncomputable section
variable {n m : Nat}

/- §§4 and 4.1. Use twice T_m so half-integral thresholds are exact. -/
def twiceT (m : Nat) := 5*m-7
def firstLinear (m : Nat) :=
  if K m+1 ≤ L m (2*m) then 2*m else max (2*m+1) ((twiceT m+1)/2)
def early (m n : Nat) := 3 ≤ m ∧ 2*m < n ∧ n ≤ firstLinear m
def earlyAvoid (c : Coloring n) (m : Nat) :=
  early m n ∧ antiRamsey n (matching m) < UsesColors c ∧ avoids c (D m)

variable {c : Coloring n} {G : Graph n} {S B : VSet n} {P Q : WalkList n}

theorem matchComparison (hm : 3 ≤ m) (hn : 2*m ≤ n) :
    (L m n ≤ K m ↔ 2*n ≤ twiceT m) ∧ (K m ≤ L m n ↔ twiceT m ≤ 2*n) := by
  have h := differenceK (by omega) hn
  unfold twiceT
  have h3 := Nat.mul_lt_mul_of_pos_left (n := 5*m-7) (m := 2*n) (k := m-2)
  have h4 := Nat.mul_lt_mul_of_pos_left (n := 2*n) (m := 5*m-7) (k := m-2)
  constructor
  · constructor
    · intro hl
      apply Classical.byContradiction; intro hf
      have := h3 (by omega) (by omega);omega
    intro ht;have := Nat.mul_le_mul_left (m-2) ht;omega
  constructor
  · intro hl
    apply Classical.byContradiction; intro hf
    have := h4 (by omega) (by omega);omega
  intro ht;have := Nat.mul_le_mul_left (m-2) ht;omega

theorem matchStart (hm : 3 ≤ m) :
    2*m ≤ firstLinear m ∧ antiRamsey (firstLinear m) (matching m) = L m (firstLinear m) ∧
    ∀ j, 2*m ≤ j → antiRamsey j (matching m) = L m j → firstLinear m ≤ j := by
  unfold firstLinear
  split
  · rename_i h
    rw [matchingSpanning hm]
    exact ⟨Nat.le_refl _,by omega,fun _ h _ => h⟩
  rename_i h
  let k := max (2*m+1) ((twiceT m+1)/2)
  have hn : 2*m < k := by unfold k;omega
  have hd := (matchComparison hm (Nat.le_of_lt hn)).2.mpr (by unfold k;omega)
  refine ⟨by omega,?_,?_⟩
  · change antiRamsey k (matching m) = L m k
    rw [matchingNonspanning hm hn]
    omega
  intro j hj he
  by_cases h' : j = 2*m
  · subst j;rw [matchingSpanning hm] at he;omega
  rw [matchingNonspanning hm (by omega)] at he
  have := (matchComparison hm hj).2.mp (by omega)
  omega

theorem dCrossover (hm : 3 ≤ m) (hn : 2*m < n) :
    (L m n ≤ K m ↔ 2*n ≤ twiceT m) ∧ (2*n ≤ twiceT m → 9 ≤ m) := by
  exact ⟨(matchComparison hm (by omega : 2*m ≤ n)).1,by unfold twiceT;omega⟩

-- Equations (4.1)–(4.2), including (7,15) and (8,17).
theorem hostRange (hs : early m n) :
    7 ≤ m ∧ 4 ≤ n-(2*m-3) ∧ n-(2*m-3) ≤ max 4 (m/2) ∧
      2*max 4 (m/2) ≤ m+1 ∧ 3*n ≤ 8*m-11 := by
  obtain ⟨hm,hn,ht⟩ := hs
  unfold firstLinear at ht
  split at ht
  · omega
  rename_i h
  have h7 : 7 ≤ m := by
    apply Classical.byContradiction
    intro h'
    have : m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 := by omega
    rcases this with rfl|rfl|rfl|rfl <;> exact h (by decide)
  unfold twiceT at ht
  omega

theorem firstHosts : firstLinear 7 = 15 ∧ firstLinear 8 = 17 ∧
    (∀ j, 3 ≤ j → j ≤ 6 → firstLinear j = 2*j) := by
  refine ⟨by decide,by decide,?_⟩
  intro j h h'
  have : j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
  rcases this with rfl|rfl|rfl|rfl <;> decide

def excess (m n : Nat) := (m-2)*(2*n-twiceT m)/2

theorem earlyColors (hs : earlyAvoid c m) :
    chooseTwo (2*m-3)+2+excess m n ≤ UsesColors c := by
  obtain ⟨⟨hm,hn,_⟩,hq,_⟩ := hs
  rw [matchingNonspanning hm hn] at hq
  have h := differenceK (m := m) (n := n) (by omega) (by omega)
  unfold K at h hq
  unfold excess twiceT
  rw [Nat.mul_sub]
  omega

-- Lines 1675–1677. These two edges come from the host.
def disjointChoice (c : Coloring n) (S : VSet n) (e f : Edge n) :=
  endsIn (outside S) e ∧ meets S f ∧ meets (outside S) f ∧
    apart (incident e) (incident f) ∧ c e ≠ c f

theorem outsideAvoidPair (hs : card S+4 ≤ n) (x y : Fin n) :
    ∃ e, endsIn (outside S) e ∧ ¬ incident e x ∧ ¬ incident e y := by
  let T : VSet n := fun v => v = x ∨ v = y ∨ S v
  have ht : card T ≤ card S+2 := by
    exact lenSubset (distinctVertices T) (r := x::y::vertices S) (fun v hv => by
      simp only [List.mem_cons,vertexMem];exact vertexMem.mp hv)
  obtain ⟨e,h⟩ := outsidePair (S := T) (by omega)
  refine ⟨e,?_,?_,?_⟩
  all_goals unfold endsIn outside T at h
  · exact ⟨fun h1 => h.1 (Or.inr (Or.inr h1)),fun h2 => h.2 (Or.inr (Or.inr h2))⟩
  · unfold incident;grind
  · unfold incident;grind

theorem crossingEnds {f : Edge n} (hi : meets S f) (ho : meets (outside S) f) :
    ∃ x y, ¬ S x ∧ S y ∧ f ∈ edgeBetween x y := by
  have h := f.property
  unfold meets outside at ho
  unfold meets at hi
  by_cases hx : S f.val.1
  · exact ⟨f.val.2,f.val.1,ho.resolve_left (by exact fun hn => hn hx),hx,
      by simp [edgeBetween,h,show ¬ f.val.2.val < f.val.1.val by omega]⟩
  exact ⟨f.val.1,f.val.2,hx,hi.resolve_left hx,by simp [edgeBetween,h]⟩

theorem outsideCrossApart {e f : Edge n} {x y : Fin n} (he : endsIn (outside S) e)
    (hx : ¬ incident e x) (hy : S y) (hf : f ∈ edgeBetween x y) :
    apart (incident e) (incident f) := by
  intro z hz h
  rcases (pairEnds hf).2.2 z h with rfl|rfl
  · exact hx hz
  rcases hz with rfl|rfl
  · exact he.1 hy
  exact he.2 hy

theorem crossingOffPair {z : Fin n} (hs : card S+4 ≤ n) (hz : S z)
    (e : Edge n) (he : endsIn (outside S) e) :
    ∃ f, meets S f ∧ meets (outside S) f ∧ apart (incident e) (incident f) := by
  obtain ⟨a,ha,h1,h2⟩ := outsideAvoidPair hs e.val.1 e.val.2
  have hne : a.val.1 ≠ z := fun eq => ha.1 (eq ▸ hz)
  obtain ⟨f,hf⟩ := pairExists hne
  have hf' : f ∈ edgeBetween a.val.1 z := by simp [hf]
  have hx : ¬ incident e a.val.1 := by unfold incident at *;grind
  have ho : ¬ S a.val.1 := ha.1
  have ht := pairVertices hf'
  refine ⟨f,?_,?_,outsideCrossApart he hx hz hf'⟩
  · unfold meets;grind
  unfold meets outside;grind

theorem chooseOutside (hs : early m n) (hq : K m < UsesColors c) (hS : card S = 2*m-3) :
    ∃ e f, disjointChoice c S e f := by
  have ⟨hm,hn,_⟩ := hostRange hs
  have ht : card S+4 ≤ n := by omega
  obtain ⟨z,hz⟩ := cardPos (S := S) (by omega)
  obtain ⟨e,he⟩ := outsidePair (S := S) (by omega)
  obtain ⟨f,hf,hf',_⟩ := crossingOffPair ht hz e he
  apply Classical.byContradiction
  intro h
  have heq : ∀ u v, endsIn (outside S) u → meets S v → meets (outside S) v →
      apart (incident u) (incident v) → c u = c v := by
    intro u v hu hv hv' ha
    exact Classical.byContradiction (fun hne => h ⟨u,v,hu,hv,hv',ha,hne⟩)
  have hc : ∀ g, meets S g → meets (outside S) g → c g = c f := by
    intro g hg hg'
    obtain ⟨x,y,_,hy,hxy⟩ := crossingEnds hf hf'
    obtain ⟨u,v,_,hv,huv⟩ := crossingEnds hg hg'
    obtain ⟨a,ha,hx,hu⟩ := outsideAvoidPair ht x u
    have h1 := heq a f ha hf hf' (outsideCrossApart ha hx hy hxy)
    have h2 := heq a g ha hg hg' (outsideCrossApart ha hu hv huv)
    exact h2.symm.trans h1
  have hu : UsesColors c ≤ size (endsIn S)+1 := by
    have hle := lenSubset (distinctErase ((completeEdges n).map c))
      (r := c f :: (edges (endsIn S)).map c) (by
        intro i hi
        obtain ⟨g,_,rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hi)
        by_cases hg : endsIn S g
        · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨g,(memEdges g).mpr hg,rfl⟩)
        apply List.mem_cons.mpr
        left
        by_cases hi : meets S g
        · exact hc g hi (by unfold endsIn at hg;unfold meets outside;grind)
        have ho : endsIn (outside S) g := by unfold meets at hi;unfold endsIn outside;grind
        obtain ⟨a,ha,ha',hd⟩ := crossingOffPair ht hz g ho
        exact (heq g a ho ha ha' hd).trans (hc a ha ha'))
    rw [List.length_cons,List.length_map] at hle
    exact hle
  rw [cliqueCount,hS] at hu
  unfold K at hq
  omega

theorem denseDegreeSum {x y : Fin n} (hx : S x) (hy : S y) (hne : x ≠ y)
    (hs : 3 ≤ card S) (hm : missing G S ≤ card S-3) :
    card S ≤ degreeIn G S x + degreeIn G S y := by
  let T := without (without S x) y
  have h1 : card (without S x) < card S :=
    cardStrict (fun _ h => h.1) hx (fun h => h.2 rfl)
  have h2 : card T < card (without S x) :=
    cardStrict (fun _ h => h.1) (x := y) ⟨hy,hne.symm⟩ (fun h => h.2 rfl)
  have h3 : card T ≤ card S-2 := by omega
  have h4 : chooseTwo (card T) ≤ chooseTwo (card S-2) :=
    Nat.div_le_div_right (Nat.mul_le_mul h3 (Nat.sub_le_sub_right h3 1))
  let H := induced G S
  let X : Graph n := fun e => H e ∧ incident e x
  let Y : Graph n := fun e => H e ∧ incident e y
  have hx' : size X ≤ degreeIn G S x := incidentBound H x
  have hy' : size Y ≤ degreeIn G S y := incidentBound H y
  have hc : countIn G S ≤ size X + size Y + chooseTwo (card T) := by
    have h := lenSubset (edgeListNodup H) (r := (edges X ++ edges Y) ++ edges (endsIn T))
      (by
        intro e he
        have hE := (memEdges e).mp he
        simp only [List.mem_append,memEdges]
        by_cases h : incident e x
        · exact Or.inl (Or.inl ⟨hE,h⟩)
        by_cases h' : incident e y
        · exact Or.inl (Or.inr ⟨hE,h'⟩)
        have hT : endsIn S e := hE.2
        unfold incident at h h'
        right
        unfold endsIn T without
        unfold endsIn at hT
        grind)
    rw [List.length_append,List.length_append] at h
    rw [← cliqueCount T]
    exact h
  have he : chooseTwo (card S) = chooseTwo (card S-2)+(card S-2)+(card S-1) := by
    conv => lhs;rw [show card S = (card S-2)+1+1 by omega,nextChoose,nextChoose]
    omega
  unfold missing at hm
  omega

theorem denseHamilton (hs : 3 ≤ card S) (hm : missing G S ≤ card S-3) :
    hasCycle G S (card S) :=
  ore hs (fun _ _ hx hy hne _ => denseDegreeSum hx hy hne hs hm)

theorem restoreDistinct {e f : Edge n} (hr : rainbow c G) (hne : c e ≠ c f) :
    ∃ R, rep c R ∧ R e ∧ R f ∧ subgraph (discard c G [c e,c f]) R := by
  let H : Graph n := fun g => g = e ∨ g = f ∨ discard c G [c e,c f] g
  have hh : rainbow c H := by
    apply rainbowOf
    intro a b ha hb he
    have hi := fun (ga : G a) (gb : G b) => repInject hr ga gb he
    simp only [H,discard,List.mem_cons] at ha hb
    grind
  obtain ⟨R,hR,hs⟩ := extendRainbow hh
  exact ⟨R,hR,hs e (Or.inl rfl),hs f (Or.inr (Or.inl rfl)),
    fun _ h => hs _ (Or.inr (Or.inr h))⟩

theorem openHamilton (hm : 7 ≤ m) (hS : card S = 2*m-3)
    {e f : Edge n} (he : disjointChoice c S e f) (hr : rainbow c G)
    (hd : missing (discard c G [c e,c f]) S ≤ 2*m-6) :
    HasRainbowCopy c (D m) := by
  obtain ⟨ho,hf,hf',ha,hne⟩ := he
  obtain ⟨x,y,hx,hy,hxy⟩ := crossingEnds hf hf'
  obtain ⟨R,hR,hE,hF,hsub⟩ := restoreDistinct hr hne
  obtain ⟨P,hp,hl⟩ := denseHamilton (G := discard c G [c e,c f]) (S := S) (by omega) (by omega)
  have hmem : y ∈ P := by
    apply Classical.byContradiction
    intro h
    have hh := cardStrict hp.2.2.1 hy h
    rw [cardList hp.2.1,hl] at hh
    omega
  have hc : cycleOn R (allV n) P :=
    ⟨hp.1,hp.2.1,fun _ _ => trivial,fun g hg => hsub g (hp.2.2.2 g hg)⟩
  obtain ⟨Q,hq,hperm,hh⟩ := cycleStart hc hmem
  have hi : inside (verts Q) S := fun _ h => hp.2.2.1 _ (hperm.mem_iff.mpr h)
  have hpath := pathPrepend hq hh (y := x) ⟨f,hxy,hF⟩ trivial (fun h => hx (hi _ h))
  have hout : ∀ v, incident e v → v ∉ x::Q := by
    intro v hv h
    rcases List.mem_cons.mp h with rfl|h
    · exact ha _ hv (pairEnds hxy).1
    rcases hv with rfl|rfl
    · exact ho.1 (hi _ h)
    exact ho.2 (hi _ h)
  have hne' : e.val.1 ≠ e.val.2 := by have := e.property;omega
  have hE' : pathEdges [e.val.1,e.val.2] = [e] := by simp [pathEdges,edgeBetween,e.property]
  apply repCopy hR
  refine ⟨[x::Q,[e.val.1,e.val.2]],⟨?_,?_⟩,?_⟩
  · have := hperm.length_eq
    simp [D];omega
  · simp only [List.flatten_cons,List.flatten_nil,List.append_nil]
    apply List.nodup_append.mpr
    refine ⟨hpath.2.1,by simp [hne'],?_⟩
    intro v hv w hw heq
    subst w
    simp at hw
    exact hout _ hw hv
  intro g hg
  simp only [onEdges,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.mem_append,
    hE',List.mem_singleton] at hg
  exact hg.elim (hpath.2.2.2 _) (fun eq => eq ▸ hE)

-- Lines 1680–1827. The graph consists of the chosen internal edges only.
structure LargestPart (c : Coloring n) (G : Graph n) (T : Parts n) (B : VSet n) : Prop where
  internal : internalRep c T G
  many : 2 ≤ T.length
  few : crossCount c T + 1 ≤ T.length
  part : B ∈ T
  largest : ∀ S ∈ T, card S ≤ card B

variable {T : Parts n}

theorem partsCount (ht : LargestPart c G T B) :
    let w := n-card B
    let r := crossCount c T
    let e₂ := countIn G (outside B)
    UsesColors c = countIn G B + e₂ + r ∧ 1 ≤ r ∧ T.length-1 ≤ w ∧
      e₂ + r ≤ chooseTwo w + 1 := by sorry

theorem largePart (hs : earlyAvoid c m) (ht : LargestPart c G T B) :
    2*n < 3*card B := by sorry

theorem joinParts (hs : earlyAvoid c m) (ht : LargestPart c G T B)
    (hp : longest G B P) (hu : longest G (outside B) Q) :
    P.length + Q.length ≤ 2*m-1 := by sorry

theorem smallPartPaths (hs : earlyAvoid c m) (ht : LargestPart c G T B)
    (hp : longest G B P) (hu : longest G (outside B) Q) (hb : card B < 2*m-3) :
    2*m ≤ P.length + Q.length := by sorry

theorem exactPartHamilton (hs : earlyAvoid c m) (ht : LargestPart c G T B)
    (hb : card B = 2*m-3) : hasPath G B (card B) := by sorry

theorem exactPartFinish (hs : earlyAvoid c m) (ht : LargestPart c G T B)
    (hb : card B = 2*m-3) (hp : hasPath G B (card B)) :
    HasRainbowCopy c (D m) := by sorry

theorem biggerPartRange (hs : earlyAvoid c m) (ht : LargestPart c G T B)
    (hb : 2*m-2 ≤ card B) (hp : longest G B P) :
    4 ≤ P.length ∧ P.length ≤ 2*m-3 ∧
    2*(countIn G (outside B) + crossCount c T) ≤ (2*m-3-P.length+3)*(n-card B) := by sorry

theorem biggerPartBounds (hs : earlyAvoid c m) (ht : LargestPart c G T B)
    (hb : 2*m-2 ≤ card B) (hp : longest G B P) :
    UsesColors c ≤ K m ∨ UsesColors c + 1 ≤ L m n := by sorry

theorem earlyConnected (hs : earlyAvoid c m) : connectedRep c := by
  apply Classical.byContradiction
  intro h
  have ⟨⟨hm,hn,_⟩,hq,hf⟩ := hs
  obtain ⟨T,R,hr,ht,hc,_⟩ := badPartition (by omega) h
  obtain ⟨X,hx⟩ := List.exists_mem_of_length_pos (l := T) (by omega)
  obtain ⟨k,⟨B,hb,rfl⟩,hmax⟩ := attain (fun k => ∃ S ∈ T, card S = k) n
    ⟨_,X,hx,rfl⟩ (by rintro _ ⟨S,_,rfl⟩;exact cardLe S)
  have hl : LargestPart c R T B :=
    ⟨hr,ht,by omega,hb,fun S h => hmax _ ⟨S,h,rfl⟩⟩
  obtain ⟨v,hv⟩ := hr.1.2.1 B hb
  obtain ⟨P,hp⟩ := getLongest R hv
  by_cases he : card B = 2*m-3
  · exact hf (exactPartFinish hs hl he (exactPartHamilton hs hl he))
  by_cases hsmall : card B < 2*m-3
  · obtain ⟨w,hw⟩ := cardPos (S := outside B) (by have := cardOutside B;omega)
    obtain ⟨Q,hu⟩ := getLongest R hw
    have := joinParts hs hl hp hu
    have := smallPartPaths hs hl hp hu hsmall
    omega
  have := biggerPartBounds hs hl (by omega) hp
  rw [matchingNonspanning hm hn] at hq
  omega

-- Lines 1830–1845. A rooted tree is encoded by its root-to-vertex paths.
def searchTree (G : Graph n) (S : VSet n) (v : Fin n) (paths : Fin n → WalkList n) :=
  S v ∧ paths v = [v] ∧
  (∀ x, S x → pathOn G S (paths x) ∧ (paths x).head? = some v ∧ (paths x).getLast? = some x ∧
    ∀ y ∈ paths x, (paths y).IsPrefix (paths x)) ∧
  ∀ x y, S x → S y → adj G x y → x ∈ paths y ∨ y ∈ paths x

def cycleBlock (G : Graph n) (P : WalkList n) (B : VSet n) :=
  longestCycle G (allV n) P ∧ block G (allV n) B ∧ inside (verts P) B

theorem blockAttachment (hg : connected G (allV n)) (hb : block G (allV n) B)
    (hs : component G (outside B) S) :
    ∃ v, B v ∧ (∃ y, S y ∧ adj G v y) ∧
      ∀ x y, B x → S y → adj G x y → x = v := by sorry

theorem outsideSearch (hg : connected G (allV n)) (hb : cycleBlock G P B)
    (hs : component G (outside B) S) (hf : ¬ hasPath G (allV n) (2*m)) :
    ∃ v paths, B v ∧ searchTree G (fun x => S x ∨ x = v) v paths ∧
      (∀ x, S x → (paths x).length + P.length ≤ 2*m) ∧
      countIn G (fun x => S x ∨ x = v) ≤ (2*m-1-P.length)*card S := by sorry

theorem longCycleGivesD (hm : 3 ≤ m) (hn : 2*m < n) (hr : rep c G)
    (hp : cycleOn G (allV n) P) (hl : 2*m-2 ≤ P.length) :
    HasRainbowCopy c (D m) := by
  by_cases h : 2*m ≤ P.length
  · have hc := pathLengthDown (openCycle hp).1 (k := 2*m) (by omega) h
    apply rainbowContain (F := [2*m]) _ (repCopy hr (copyPath hc))
    exact (sandwich (by simp [allEven,D];omega) (m := m) (by simp [D];omega)).2
  obtain ⟨e,he⟩ := outsidePair (S := verts P) (by rw [cardList hp.2.1];omega)
  obtain ⟨Q,hq,hperm⟩ := cycleAvoidColor hp hr e
  have hq' : pathOn (swapIn c G e) (verts P) Q :=
    ⟨hq.1,hq.2.1,fun _ hv => hperm.mem_iff.mpr hv,hq.2.2.2⟩
  obtain ⟨T,ht,htl⟩ := pathLengthDown hq' (k := 2*m-2) (by omega)
    (by rw [← hperm.length_eq];exact hl)
  have h1 : e.val.1 ∉ T := fun h' => he.1 (ht.2.2.1 _ h')
  have h2 : e.val.2 ∉ T := fun h' => he.2 (ht.2.2.1 _ h')
  have hne : e.val.1 ≠ e.val.2 := by have := e.property;omega
  have hE : pathEdges [e.val.1,e.val.2] = [e] := by simp [pathEdges,edgeBetween,e.property]
  apply repCopy (exchange hr e)
  refine ⟨[T,[e.val.1,e.val.2]],⟨by simp [D,htl],?_⟩,?_⟩
  · simp [List.nodup_append,List.nodup_cons,ht.2.1,hne]
    grind
  intro f hf
  simp only [onEdges,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.mem_append,
    hE,List.mem_singleton] at hf
  exact hf.elim (ht.2.2.2 _) Or.inl

theorem countAllEdges (G : Graph n) : countIn G (allV n) = size G := by
  have he : induced G (allV n) = G := by
    apply funext
    intro e
    simp [induced,endsIn,allV]
  rw [countIn,he]

theorem pathVertexConnected (hp : pathOn G (allV n) P) : connected G (verts P) := by
  have hh := List.head?_eq_some_head hp.1
  obtain ⟨T,ht,hx⟩ := componentAt G (S := verts P) (List.mem_of_head? hh)
  have he : T = verts P := by
    apply funext
    intro y
    apply propext
    refine ⟨ht.1 _,fun hy => ?_⟩
    obtain ⟨U,V,h⟩ := List.mem_iff_append.mp hy
    have he' : P = (U ++ [y]) ++ V := by simp [h]
    have hne : U ++ [y] ≠ [] := by simp
    have h1 := List.head?_eq_some_head hne
    have h2 : (U ++ [y]).head? = P.head? := by
      rw [he',List.head?_append (l := U++[y]),h1];rfl
    have hs : pathOn G (verts P) (U ++ [y]) := by
      rw [he'] at hp ⊢
      exact ⟨hne,(List.nodup_append.mp hp.2.1).1,fun _ hu =>
        List.mem_append.mpr (Or.inl hu),(linkSplit (P := U++[y]) (G := G) hp.2.2.2).1⟩
    exact pathPropagate hs (h2.trans hh) (by simp) hx
      (fun i j hi _ hj => ht.2.2 i j hi hj)
  rw [← he]
  exact ht.2.1

theorem cycleVertexTwoConnected (hp : cycleOn G (allV n) P) :
    twoConnected G (verts P) := by
  refine ⟨by rw [cardList hp.2.1];exact hp.1,pathVertexConnected (openCycle hp).1,?_⟩
  intro x hx
  obtain ⟨Q,hq,hperm,hh⟩ := cycleStart hp hx
  obtain ⟨t,rfl⟩ := List.head?_eq_some_iff.mp hh
  obtain ⟨hne,hd⟩ := List.nodup_cons.mp hq.2.1
  have hlen := hperm.length_eq
  have ht : t ≠ [] := by
    have := hp.1
    intro h
    rw [h,List.length_cons,List.length_nil] at hlen
    omega
  have he : without (verts P) x = verts t := by
    apply funext
    intro y
    apply propext
    simp only [without,verts,hperm.mem_iff,List.mem_cons]
    grind
  rw [he]
  exact pathVertexConnected ⟨ht,hd,fun _ _ => trivial,
    (linkSplit (G := G) (P := [x]) hq.2.2.2).2⟩

theorem cycleBlockExists (hp : longestCycle G (allV n) P) : ∃ B, cycleBlock G P B := by
  obtain ⟨k,⟨B,hi,hb,rfl⟩,hmax⟩ := attain
    (fun k => ∃ B, inside (verts P) B ∧ twoConnected G B ∧ card B = k) n
    ⟨_,verts P,fun _ h => h,cycleVertexTwoConnected hp.1,rfl⟩ (by
      rintro _ ⟨S,_,_,rfl⟩;exact cardLe S)
  refine ⟨B,hp,⟨fun _ _ => trivial,hb,?_⟩,hi⟩
  intro T hsub _ ht x hx
  apply Classical.byContradiction
  intro hn
  have hu := hmax _ ⟨T,fun v h => hsub v (hi v h),ht,rfl⟩
  exact Nat.not_le_of_gt (cardStrict hsub hx hn) hu

theorem acyclicEndpointBound {x : Fin n} {t : WalkList n} (hp : longest G S (x::t))
    (hno : ¬ ∃ P, cycleOn G (allV n) P) : degreeIn G S x ≤ 1 := by
  have ht : inside (neighbors (induced G S) x) (verts (t.take 1)) := by
    intro y hy
    obtain ⟨e,he,hg,hS⟩ := hy
    have ha : adj G y x := adjSym ⟨e,he,hg⟩
    have hy' : S y := by
      rcases (pairEnds he).2.1 with rfl|rfl
      · exact hS.1
      exact hS.2
    have hmem : y ∈ x::t := by
      apply Classical.byContradiction
      intro h
      have := hp.2 _ (pathPrepend hp.1 rfl ha hy' h)
      simp only [List.length_cons] at this;omega
    have hu := (List.mem_cons.mp hmem).resolve_left (adjNe ha)
    cases t with
    | nil => simp at hu
    | cons w u =>
      rcases List.mem_cons.mp hu with rfl|hu
      · simp [verts]
      obtain ⟨U,V,rfl⟩ := List.mem_iff_append.mp hu
      let Q := x::w::(U ++ [y])
      have hq : x::w::(U ++ y::V) = Q ++ V := by simp [Q]
      rw [hq] at hp
      have hh : linked G Q := (linkSplit (P := Q) (Q := V) (G := G) hp.1.2.2.2).1
      have hr : Q.getLast? = some y := by
        change ((x::w::U) ++ [y]).getLast? = some y
        rw [List.getLast?_append];rfl
      apply False.elim
      apply hno
      refine ⟨Q,⟨by simp [Q],(List.nodup_append.mp hp.1.2.1).1,fun _ _ => trivial,?_⟩⟩
      exact linkJoin hh (Q := [x])
        (by simp [linked,subgraph,pathGraph,onEdges,pathEdges]) hr rfl ha
  have hh := cardMono ht
  rw [cardList ((List.nodup_cons.mp hp.1.2.1).2.sublist (List.take_sublist _ _)),
    List.length_take] at hh
  exact Nat.le_trans hh (Nat.min_le_left _ _)

theorem acyclicSizeBound (G : Graph n) (hno : ¬ ∃ P, cycleOn G (allV n) P) : size G ≤ n := by
  let rec aux (d : Nat) (T : VSet n) (hd : card T ≤ d) : countIn G T ≤ card T := by
    by_cases hpos : 0 < card T
    · obtain ⟨v,hv⟩ := cardPos hpos
      obtain ⟨P,hp⟩ := getLongest G hv
      obtain ⟨x,t,rfl⟩ := List.exists_cons_of_ne_nil hp.1.1
      have hx := hp.1.2.2.1 x (by simp [verts])
      have hlt : card (without T x) < card T :=
        cardStrict (fun _ h => h.1) hx (fun h => h.2 rfl)
      have hi := aux (d-1) (without T x) (by omega)
      let J : Graph n := fun e => induced G T e ∧ incident e x
      have hu : size J ≤ 1 := Nat.le_trans (incidentBound (induced G T) x)
        (acyclicEndpointBound hp hno)
      have he : countIn G T = countIn G (without T x) + size J := by
        apply splitSize (induced G T) (induced G (without T x)) J
        · intro e;unfold J induced endsIn without incident;grind
        intro e;unfold J induced endsIn without incident;grind
      omega
    have hn : ∀ x, ¬ T x := by
      intro x hx
      have hh : 1 ≤ card T := lenSubset (show [x].Nodup by simp)
        (r := vertices T) (by intro y h;rw [List.mem_singleton] at h;subst y;exact vertexMem.mpr hx)
      omega
    have he : edges (induced G T) = [] :=
      List.eq_nil_iff_forall_not_mem.mpr (fun e h => hn _ ((memEdges _).mp h).2.1)
    simp [countIn,size,he]
  termination_by d
  have := aux n (allV n) (cardLe _)
  rwa [countAllEdges,cardAll] at this

theorem getBlock (hs : earlyAvoid c m) (hr : rep c G) (hg : connected G (allV n)) :
    ∃ P B, cycleBlock G P B := by
  have ⟨hm,_,_,_,hn⟩ := hostRange hs.1
  have hn' := hs.1.2.1
  have hq := hs.2.1
  have hk := cliqueKLower (m := m) (n := n) (by omega) (by omega) (matchingSum m)
    (by intro i hi;simp [(List.mem_replicate.mp hi).2])
  unfold K at hk
  have hgt : n < size G := by
    rw [repSize hr]
    have hh := twiceChoose (2*m-3)
    have hmul := Nat.mul_le_mul_left (2*m-3) (show 5 ≤ 2*m-3 by omega)
    omega
  have hex : ∃ p, cycleOn G (allV n) p := by
    apply Classical.byContradiction
    intro h
    exact Nat.not_le_of_gt hgt (acyclicSizeBound G h)
  obtain ⟨Q,hq'⟩ := hex
  obtain ⟨k,⟨P,hp,rfl⟩,hmax⟩ := attain
    (fun k => ∃ P, cycleOn G (allV n) P ∧ P.length = k) n ⟨_,Q,hq',rfl⟩ (by
      rintro _ ⟨Q,hQ,rfl⟩;rw [← cardList hQ.2.1];exact cardLe _)
  have _ := hg
  exact ⟨P,cycleBlockExists ⟨hp,fun R hR => hmax _ ⟨R,hR,rfl⟩⟩⟩

-- Equation (4.4) and lines 1847–1864.
structure EarlyBlock (c : Coloring n) (m : Nat) (G : Graph n) (P : WalkList n)
    (B : VSet n) : Prop where
  avoid : earlyAvoid c m
  repr : rep c G
  conn : connected G (allV n)
  longest : cycleBlock G P B

theorem countTouchingComponents {k : Nat} (G : Graph n) (B : VSet n)
    (hcomp : ∀ S, component G (outside B) S → size (fun e => G e ∧ meets S e) ≤ k * card S) :
    size G ≤ countIn G B + k * (n-card B) := by
  let J := fun (T : VSet n) (e : Edge n) => G e ∧ meets T e
  let rec aux (d : Nat) (T : VSet n) (hd : card T ≤ d) (hi : inside T (outside B))
      (hc : ∀ x y, T x → outside B y → adj G x y → T y) :
      size (J T) ≤ k*card T := by
    by_cases hpos : 0 < card T
    · obtain ⟨x,hx⟩ := cardPos hpos
      obtain ⟨U,hu,hux⟩ := componentAt G (hi x hx)
      have hsub : inside U T :=
        propagate hu.2.1 hux hx (fun i j hit _ hj => hc i j hit (hu.1 j hj))
      let V := diffV T U
      have hv : inside V T := fun _ h => h.1
      have hv' : inside V (outside B) := fun _ h => hi _ h.1
      have hlt : card V < card T := cardStrict hv hx (fun h => h.2 hux)
      have hcl : ∀ i j, V i → outside B j → adj G i j → V j := by
        intro i j hiv hj ha
        exact ⟨hc i j hiv.1 hj ha,fun hj' => hiv.2 (hu.2.2 _ _ hj' (hv' _ hiv) (adjSym ha))⟩
      have hsum := disjointCard (show apart U V from fun _ hu hv => hv.2 hu) hsub hv
      have hle : size (J T) ≤ size (J U) + size (J V) := by
        have h := lenSubset (edgeListNodup (J T)) (r := edges (J U) ++ edges (J V)) (by
          intro e he
          simp only [memEdges,List.mem_append,J,meets,V,diffV] at he ⊢
          grind)
        rw [List.length_append] at h
        exact h
      have h1 : size (J U) ≤ k*card U := hcomp U hu
      have h2 := aux (d-1) V (by omega) hv' hcl
      have h3 := Nat.mul_le_mul_left k hsum
      rw [Nat.mul_add] at h3
      omega
    have hn : ∀ x, ¬ T x := by
      intro x hx
      have hh : 1 ≤ card T := lenSubset (show [x].Nodup by simp)
        (r := vertices T) (by intro y h;rw [List.mem_singleton] at h;subst y;exact vertexMem.mpr hx)
      omega
    have he : edges (J T) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro e h
      exact ((memEdges _).mp h).2.elim (hn _) (hn _)
    simp [size,he]
  termination_by d
  have h := aux (card (outside B)) (outside B) (Nat.le_refl _) (fun _ h => h)
    (fun _ _ _ h _ => h)
  have hs : size G = countIn G B + size (J (outside B)) := by
    apply splitSize G (induced G B) (J (outside B))
    · intro e
      unfold induced endsIn J meets outside
      grind
    intro e
    unfold induced endsIn J meets outside
    grind
  rw [show n-card B = card (outside B) by have := cardOutside B;omega]
  omega

theorem outsideComponentBound (hg : connected G (allV n)) (hb : cycleBlock G P B)
    (hs : component G (outside B) S) (hf : ¬ hasPath G (allV n) (2*m)) :
    size (fun e => G e ∧ meets S e) ≤ (2*m-1-P.length) * card S := by
  obtain ⟨v,paths,hv,ht,_,he⟩ := outsideSearch hg hb hs hf
  obtain ⟨w,_,_,hw⟩ := blockAttachment hg hb.2.1 hs
  have hvw : v = w := by
    obtain ⟨x,hx⟩ := hs.2.1.1
    obtain ⟨hp,hh,hl,_⟩ := ht.2.2.1 x (Or.inl hx)
    apply Classical.byContradiction
    intro hn
    have h : x = v := by
      apply pathPropagate hp hh hl (T := fun z => z = v) rfl
      rintro i j rfl _ hj ha
      exact hj.elim (fun h => False.elim (hn (hw _ _ hv h ha))) id
    exact hs.1 _ hx (h ▸ hv)
  subst w
  have aux (x y : Fin n) (hx : S x) (ha : adj G x y) : S y ∨ y = v := by
    by_cases hy : B y
    · exact Or.inr (hw y x hy hx (adjSym ha))
    exact Or.inl (hs.2.2 _ _ hx hy ha)
  apply Nat.le_trans _ he
  have hle := lenSubset (edgeListNodup (fun e => G e ∧ meets S e))
    (r := edges (induced G (fun x => S x ∨ x = v))) (by
      intro e h
      obtain ⟨hg',hh⟩ := (memEdges _).mp h
      apply (memEdges _).mpr
      refine ⟨hg',?_⟩
      rcases hh with h|h
      · exact ⟨Or.inl h,aux _ _ h (edgeAdj hg')⟩
      exact ⟨aux _ _ h (adjSym (edgeAdj hg')),Or.inl h⟩)
  exact hle

theorem longestBlock (hb : EarlyBlock c m G P B) :
    P.length ≤ 2*m-3 ∧ 2*UsesColors c ≤ P.length*(n-1) ∧
    UsesColors c - countIn G B ≤ (2*m-3-P.length+2)*(n-card B) := by
  have hm := hb.avoid.1.1
  have hn := hb.avoid.1.2.1
  have hr := hb.repr
  have hf := hb.avoid.2.2
  have hu : P.length ≤ 2*m-3 := by
    apply Classical.byContradiction
    intro h
    exact hf (longCycleGivesD hm hn hr hb.longest.1.1 (by omega))
  have he := egCycle hb.longest.1
  rw [cardAll,countAllEdges,repSize hr] at he
  refine ⟨hu,he,?_⟩
  have hno : ¬ hasPath G (allV n) (2*m) := by
    intro h
    apply hf
    apply rainbowContain (F := [2*m]) _ (repCopy hr (copyPath h))
    exact (sandwich (by simp [allEven,D];omega) (m := m) (by simp [D];omega)).2
  have ht := countTouchingComponents G B (fun _ hs =>
    outsideComponentBound hb.conn hb.longest hs hno)
  rw [repSize hr,show 2*m-1-P.length = 2*m-3-P.length+2 by omega] at ht
  omega

theorem circumferenceLower (hb : EarlyBlock c m G P B) :
    3*(2*m-3) < 4*P.length ∧ 4*(2*m-3-P.length) < 2*m-3 := by
  have hs := hb.avoid.1
  have ⟨hm,_,hu,_,_⟩ := hostRange hs
  have hn := hs.2.1
  have hq := earlyColors hb.avoid
  have hc := (longestBlock hb).2.1
  by_cases he : m = 7
  · have hn' : n = 15 := by omega
    subst m n
    change 55+2+5 ≤ UsesColors c at hq
    change 2*UsesColors c ≤ P.length*14 at hc
    omega
  have h3 : 3*(n-1) ≤ 4*(2*m-4) := by omega
  have h : 3*(2*m-3) < 4*P.length := by
    apply Classical.byContradiction
    intro hle
    have ht := Nat.mul_le_mul_right (n-1) (show 4*P.length ≤ 3*(2*m-3) by omega)
    have ht' := Nat.mul_le_mul_left (2*m-3) h3
    have hh := twiceChoose (2*m-3)
    rw [show 2*m-4 = (2*m-3)-1 by omega,Nat.mul_left_comm (2*m-3) 3,
      Nat.mul_left_comm (2*m-3) 4,Nat.mul_sub (2*m-3) (2*m-3) 1,Nat.mul_one] at ht'
    rw [Nat.mul_assoc,Nat.mul_assoc] at ht
    omega
  omega

-- Lines 1866–1949. Scaled integer endpoint estimates avoid rounding.
def twiceBlockGap (m n l : Nat) : Int :=
  ((l : Int)+1)*(4*(m : Int)-8-l) - 4*((n : Int)-2*m+4) - 2*(l : Int)*(n-(2 : Int)*m+4+l)

theorem largerBlockGap (hs : early m n) {l : Nat} (hl : 4*l ≤ 2*m-3) :
    0 ≤ twiceBlockGap m n l := by
  have ⟨hm,_,hu,hw,_⟩ := hostRange hs
  have hn := hs.2.1
  let d : Int := (n : Int) - 2*m + 3
  have hd : 2*d ≤ m+1 := by unfold d; omega
  have he : twiceBlockGap m n l = (4*(m : Int)-12-4*d) +
      l*(4*(m : Int)-11-2*d-3*l) := by
    unfold twiceBlockGap d
    grind
  rw [he]
  exact Int.add_nonneg (by omega) (Int.mul_nonneg (by omega) (by omega))

theorem blockCliqueBound {b p : Nat} (hs : early m n) (hb : b ≤ n)
    (hp : p < b) (hu : p ≤ 2*m-3) (hl : 4*(2*m-3-p) ≤ 2*m-3) :
    h b (p+1) 2 + (2*m-3-p+2)*(n-b) ≤ chooseTwo (2*m-3) := by
  have hm := (hostRange hs).1
  have hg := largerBlockGap hs hl
  have twice (k : Nat) : 2*(chooseTwo k : Int) = (k : Int)*k-k := by
    have hh := twiceChoose k
    rw [← Int.natCast_mul]
    omega
  have hpos : 0 ≤ 2*((2*m-3-p : Nat) : Int)*(b-(p : Int)-1) :=
    Int.mul_nonneg (by omega) (by omega)
  have he : 2*(chooseTwo (2*m-3) : Int) -
      2*((h b (p+1) 2 + (2*m-3-p+2)*(n-b) : Nat) : Int) =
      twiceBlockGap m n (2*m-3-p) + 2*((2*m-3-p : Nat) : Int)*(b-(p : Int)-1) := by
    unfold twiceBlockGap h
    simp only [Int.natCast_add,Int.natCast_mul,Int.mul_add,twice]
    rw [Int.natCast_sub hb,Int.natCast_sub hu,Int.natCast_sub (show 3 ≤ 2*m by omega),
      Int.natCast_sub (show 2 ≤ p+1 by omega),Int.natCast_sub (show p+1 ≤ b+2 by omega)]
    simp only [Int.natCast_add,Int.natCast_mul]
    grind
  omega

theorem hLinearIdentity {b k z : Nat} (hb : k ≤ b) (hz : 2*z ≤ k) :
    h b k z + chooseTwo (z+1) = z*b + chooseTwo (k-2*z) := by
  have ha := twiceChoose (k-z)
  have hc := twiceChoose (z+1)
  have hd := twiceChoose (k-2*z)
  let r := k-2*z
  let t := b-k
  unfold h
  rw [show k-z = z+r by omega] at ha ⊢
  rw [show b+z-k = t+z by omega,show b = 2*z+r+t by omega]
  change 2*chooseTwo r+r = r*r at hd
  change chooseTwo (z+r)+z*(t+z)+chooseTwo (z+1) = z*(2*z+r+t)+chooseTwo r
  grind

theorem hLinearMono {b z w : Nat} (hz : z ≤ w) (hw : w ≤ b) :
    z*b + chooseTwo (w+1) ≤ w*b + chooseTwo (z+1) := by
  induction w with
  | zero => have : z = 0 := by omega
            subst z
            exact Nat.le_refl _
  | succ w ih =>
    by_cases he : z = w+1
    · subst z; exact Nat.le_refl _
    have := ih (by omega) (by omega)
    rw [nextChoose (w+1),Nat.succ_mul]
    omega

theorem blockLinearBound {b p : Nat} (hs : early m n) (hb : b ≤ n)
    (hp : p < b) (hu : p ≤ 2*m-3) (hl : 4*(2*m-3-p) ≤ 2*m-3) :
    h b (p+1) (p/2) + (2*m-3-p+2)*(n-b) ≤ L m n := by
  have hm := (hostRange hs).1
  have hl' := linearIdentity (m := m) (n := n) (by omega) (Nat.le_of_lt hs.2.1)
  have hh := hLinearIdentity (b := b) (k := p+1) (z := p/2) hp (by omega)
  have ht := hLinearMono (b := b) (z := p/2) (w := m-2) (by omega) (by omega)
  rw [show m-2+1 = m-1 by omega] at ht
  have he : chooseTwo (p+1-2*(p/2)) ≤ 1 := by
    have : p+1-2*(p/2) = 1 ∨ p+1-2*(p/2) = 2 := by omega
    rcases this with h|h <;> rw [h] <;> decide
  have ho := Nat.mul_le_mul_right (n-b) (show 2*m-3-p+2 ≤ m-2 by omega)
  have ha : (m-2)*b+(m-2)*(n-b) = (m-2)*n := by
    rw [← Nat.mul_add,show b+(n-b) = n by omega]
  omega

theorem largerBlock (hb : EarlyBlock c m G P B) (hl : P.length < card B) :
    UsesColors c ≤ chooseTwo (2*m-3) ∨ UsesColors c ≤ L m n := by
  have hs := hb.avoid.1
  have hm := (hostRange hs).1
  obtain ⟨hu,_,ho⟩ := longestBlock hb
  have ht := (circumferenceLower hb).2
  have hc : circBelow G B (P.length+1) := by
    intro Q hq
    exact Nat.lt_succ_of_le (hb.longest.1.2 Q
      ⟨hq.1,hq.2.1,fun _ _ => trivial,hq.2.2.2⟩)
  have hk := kopylovCycle (k := P.length+1) hb.longest.2.1.2.1 hl (by omega) hc
  rw [Nat.add_sub_cancel] at hk
  have h1 := blockCliqueBound hs (cardLe B) hl hu (Nat.le_of_lt ht)
  have h2 := blockLinearBound hs (cardLe B) hl hu (Nat.le_of_lt ht)
  omega

def twiceBlockExcess (m n l : Nat) : Int :=
  2*((l : Int)+2)*(n-(2 : Int)*m+3+l) - l*(4*(m : Int)-7-l)

theorem shortBlockEstimate (hb : EarlyBlock c m G P B) (he : card B = P.length)
    (hl : P.length < 2*m-3) :
    2*(UsesColors c - (chooseTwo (2*m-3) : Int)) ≤ twiceBlockExcess m n (2*m-3-P.length) := by
  have hq := (longestBlock hb).2.2
  have hs : countIn G B ≤ chooseTwo (card B) := by
    rw [← cliqueCount B]
    exact lenSubset (edgeListNodup _) (r := edges (endsIn B))
      fun e h => (memEdges e).mpr ((memEdges e).mp h).2
  rw [he] at hs hq
  have twice (k : Nat) : 2*(chooseTwo k : Int) = (k : Int)*k-k := by
    have hh := twiceChoose k
    rw [← Int.natCast_mul]
    omega
  have hm := (hostRange hb.avoid.1).1
  have hn : P.length ≤ n := by rw [← he];exact cardLe _
  have ht : twiceBlockExcess m n (2*m-3-P.length) =
      2*(((2*m-3-P.length+2)*(n-P.length) : Nat) : Int) -
      (2*(chooseTwo (2*m-3) : Int) - 2*(chooseTwo P.length : Int)) := by
    unfold twiceBlockExcess
    rw [twice,twice,Int.natCast_mul,Int.natCast_add,Int.natCast_sub hn,
      Int.natCast_sub (Nat.le_of_lt hl),Int.natCast_sub (show 3 ≤ 2*m by omega),Int.natCast_mul]
    grind
  rw [ht]
  omega

theorem shortBlockGap (hs : early m n) {l : Nat} (h1 : 1 ≤ l) (h2 : 4*l ≤ 2*m-3) :
    twiceBlockExcess m n l < 2*(2 + (excess m n : Int)) := by
  have hm := (hostRange hs).1
  have hn := hs.2.1
  let a : Int := 2*(n : Int) - 5*m + 7
  have he : twiceBlockExcess m n l = ((l : Int)+2)*a + 11 - m +
      ((l : Int)-1)*(3*(l : Int)+13-3*m) := by
    unfold twiceBlockExcess a
    grind
  have hg : ((l : Int)-1)*(3*(l : Int)+13-3*m) ≤ 0 :=
    Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
  rw [he]
  by_cases hp : 0 < a
  · have ha : a = ((2*n-twiceT m : Nat) : Int) := by
      unfold a at hp ⊢
      unfold twiceT
      omega
    have hu := Int.mul_le_mul_of_nonneg_right
      (show (l : Int)+2 ≤ ((m-2 : Nat) : Int)-1 by omega) (Int.le_of_lt hp)
    rw [Int.sub_mul,Int.one_mul,ha,← Int.natCast_mul] at hu
    rw [ha]
    unfold excess
    have hb : m = 7 → 2 ≤ a := by unfold a;omega
    omega
  have hl := Int.mul_nonpos_of_nonneg_of_nonpos (show (0 : Int) ≤ (l : Int)+2 by omega)
    (show a ≤ 0 by omega)
  have h9 : 9 ≤ m := by unfold a at hp;omega
  omega

theorem fullBlock (hb : EarlyBlock c m G P B) (he : card B = P.length)
    (hl : P.length = 2*m-3) :
    missing G B ≤ 2*(n-(2*m-3))-2 ∧ HasRainbowCopy c (D m) := by
  have hs := hb.avoid.1
  have ⟨hm,hw,hu,ht,_⟩ := hostRange hs
  have hq := earlyColors hb.avoid
  have hb' := he.trans hl
  have ho := (longestBlock hb).2.2
  rw [hl,hb',Nat.sub_self,Nat.zero_add] at ho
  have hd : missing G B ≤ 2*(n-(2*m-3))-2 := by
    unfold missing
    rw [hb']
    omega
  refine ⟨hd,?_⟩
  obtain ⟨e,f,hf⟩ := chooseOutside hs (c := c) (by unfold K;omega) hb'
  have hr := hb.repr
  apply openHamilton hm hb' hf hr.1
  obtain ⟨u,hgu,hcu⟩ := hr.2 e
  obtain ⟨v,hgv,hcv⟩ := hr.2 f
  have hle : countIn G B ≤ countIn (discard c G [c e,c f]) B + 2 := by
    apply lenSubset (edgeListNodup (induced G B))
      (r := u::v::edges (induced (discard c G [c e,c f]) B))
    intro g hg
    obtain ⟨hg',hB⟩ := (memEdges g).mp hg
    by_cases h : c g = c e
    · exact List.mem_cons.mpr (Or.inl (repInject hr.1 hg' hgu (h.trans hcu.symm)))
    apply List.mem_cons_of_mem
    by_cases h' : c g = c f
    · exact List.mem_cons.mpr (Or.inl (repInject hr.1 hg' hgv (h'.trans hcv.symm)))
    exact List.mem_cons_of_mem _ ((memEdges g).mpr ⟨⟨hg',by simp [h,h']⟩,hB⟩)
  unfold missing at hd ⊢
  omega

theorem earlyD (hs : early m n) : antiRamsey n (D m) ≤ max (K m) (L m n) := by
  apply arBound.mpr
  intro d hf
  apply Classical.byContradiction
  intro h
  have ht : earlyAvoid d m :=
    ⟨hs,by rw [matchingNonspanning hs.1 hs.2.1];omega,hf⟩
  obtain ⟨R,hr,hg⟩ := earlyConnected ht
  obtain ⟨p,B,hp⟩ := getBlock ht hr hg
  have hb : EarlyBlock d m R p B := ⟨ht,hr,hg,hp⟩
  have hle := cardMono hp.2.2
  rw [cardList hp.1.1.2.1] at hle
  by_cases hl : p.length < card B
  · have := largerBlock hb hl
    unfold K at h
    omega
  have he : card B = p.length := by omega
  by_cases hd : p.length = 2*m-3
  · exact hf (fullBlock hb he hd).2
  have := (longestBlock hb).1
  have h' := (circumferenceLower hb).2
  have := shortBlockEstimate hb he (by omega)
  have := shortBlockGap (l := 2*m-3-p.length) hs (by omega) (by omega)
  have := earlyColors ht
  omega

theorem throughFirst (hm : 3 ≤ m) (hn : 2*m ≤ n) (hb : n ≤ firstLinear m) :
    antiRamsey n (D m) ≤ antiRamsey n (matching m) := by
  by_cases he : n = 2*m
  · subst n;exact spanningD hm
  have ht : 2*m < n := by omega
  rw [matchingNonspanning hm ht]
  exact earlyD ⟨hm,ht,hb⟩

theorem baseD (hm : 3 ≤ m) : antiRamsey (firstLinear m) (D m) = L m (firstLinear m) := by
  obtain ⟨hn,he,_⟩ := matchStart hm
  apply Nat.le_antisymm
  · rw [← he];exact throughFirst hm hn (Nat.le_refl _)
  exact linearLower hm hn (by simp [D];omega) (by simp [allEven,D];omega)

theorem stepD (hm : 3 ≤ m) (hn : firstLinear m < n)
    (ih : antiRamsey (n-1) (D m) ≤ L m (n-1)) : antiRamsey n (D m) ≤ L m n := by
  have hn' : 2*m < n := Nat.lt_of_le_of_lt (matchStart hm).1 hn
  apply arBound.mpr
  intro d hf
  apply Classical.byContradiction
  intro h
  apply hf
  apply forceD hm hn'
  intro G hr
  have := deletionMin hf G hr
  have := linearStep hm hn'
  omega

theorem nonspanningD (hm : 3 ≤ m) (hn : 2*m < n) :
    antiRamsey n (D m) ≤ max (K m) (L m n) := by
  by_cases hb : n ≤ firstLinear m
  · exact earlyD ⟨hm,hn,hb⟩
  apply Nat.le_trans _ (Nat.le_max_right _ _)
  have hl : firstLinear m ≤ n := by omega
  clear hn hb
  induction n with
  | zero => have := (matchStart hm).1;omega
  | succ k ih =>
    by_cases he : k+1 = firstLinear m
    · rw [he,baseD hm]
      exact Nat.le_refl _
    exact stepD hm (by omega) (ih (by omega))

theorem isolatedForest {F : List Nat} (hf : allEven F) (hs : F.sum = 2*m) (h2 : 2 ∈ F)
    (hn : 2*m ≤ n) : antiRamsey n F = antiRamsey n (matching m) := by
  by_cases hm : 3 ≤ m
  case neg => rw [smallIsolated hf hs h2 (by omega)]
  by_cases h : n = 2*m
  · subst n;exact isolatedSpanning hf hs h2
  apply Nat.le_antisymm _ (monotoneAR (sandwich hf hs).1 (by omega))
  apply Nat.le_trans (monotoneAR (reserveEdge hf hs (by omega) h2) (by simp [D];omega))
  rw [matchingNonspanning hm (by omega)]
  exact nonspanningD hm (by omega)

end
end EvenForest
