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

theorem chooseOutside (hs : early m n) (hq : K m < UsesColors c) (hS : card S = 2*m-3) :
    ∃ e f, disjointChoice c S e f := by sorry

theorem openHamilton (hm : 7 ≤ m) (hS : card S = 2*m-3)
    {e f : Edge n} (he : disjointChoice c S e f) (hr : rainbow c G)
    (hd : missing (discard c G [c e,c f]) S ≤ 2*m-6) :
    HasRainbowCopy c (D m) := by sorry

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

theorem getBlock (hs : earlyAvoid c m) (hr : rep c G) (hg : connected G (allV n)) :
    ∃ P B, cycleBlock G P B := by sorry

-- Equation (4.4) and lines 1847–1864.
structure EarlyBlock (c : Coloring n) (m : Nat) (G : Graph n) (P : WalkList n)
    (B : VSet n) : Prop where
  avoid : earlyAvoid c m
  repr : rep c G
  conn : connected G (allV n)
  longest : cycleBlock G P B

theorem longestBlock (hb : EarlyBlock c m G P B) :
    P.length ≤ 2*m-3 ∧ 2*UsesColors c ≤ P.length*(n-1) ∧
    UsesColors c - countIn G B ≤ (2*m-3-P.length+2)*(n-card B) := by sorry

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

theorem largerBlock (hb : EarlyBlock c m G P B) (hl : P.length < card B) :
    UsesColors c ≤ chooseTwo (2*m-3) ∨ UsesColors c ≤ L m n := by sorry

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
    missing G B ≤ 2*(n-(2*m-3))-2 ∧ HasRainbowCopy c (D m) := by sorry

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

-- Theorem 4.1, including m = 1.
theorem oneEdgeCase {F : List Nat} (hf : allEven F) (hs : F.sum = 2) (h2 : 2 ∈ F) :
    F = matching 1 := by
  have hl := sumLower (F := F) (k := 2) fun i h => (hf i h).1
  have hpos := List.length_pos_of_mem h2
  obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp (show F.length = 1 by omega)
  simp at h2
  subst a;rfl

theorem isolatedForest {F : List Nat} (hf : allEven F) (hs : F.sum = 2*m) (h2 : 2 ∈ F)
    (hn : 2*m ≤ n) : antiRamsey n F = antiRamsey n (matching m) := by
  have hl := sumLower (F := F) (k := 2) fun i h => (hf i h).1
  have hp := List.length_pos_of_mem h2
  by_cases he : m = 1
  · subst m;rw [oneEdgeCase hf hs h2]
  by_cases he' : m = 2
  · subst m
    have hh : 2 ≤ F.length := by
      apply Classical.byContradiction
      intro h
      obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp (show F.length = 1 by omega)
      simp at hs h2;omega
    rw [onlyTwoEdges ⟨hh,hf⟩ hs];rfl
  have hm : 3 ≤ m := by omega
  apply Nat.le_antisymm _ (monotoneAR (sandwich hf hs).1 (by omega))
  apply Nat.le_trans (monotoneAR (reserveEdge hf hs (by omega) h2) (by simp [D];omega))
  by_cases h : n = 2*m
  · subst n;exact spanningD hm
  rw [matchingNonspanning hm (by omega)]
  exact nonspanningD hm (by omega)

end
end EvenForest
