import EvenForest.Spanning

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

theorem matchStart (hm : 3 ≤ m) :
    2*m ≤ firstLinear m ∧ antiRamsey (firstLinear m) (matching m) = L m (firstLinear m) ∧
    ∀ j, 2*m ≤ j → antiRamsey j (matching m) = L m j → firstLinear m ≤ j := by sorry

theorem dCrossover (hm : 3 ≤ m) (hn : 2*m < n) :
    (L m n ≤ K m ↔ 2*n ≤ twiceT m) ∧ (2*n ≤ twiceT m → 9 ≤ m) := by sorry

-- Equations (4.1)–(4.2), including (7,15) and (8,17).
theorem hostRange (hs : early m n) :
    7 ≤ m ∧ 4 ≤ n-(2*m-3) ∧ n-(2*m-3) ≤ max 4 (m/2) ∧
      2*max 4 (m/2) ≤ m+1 ∧ 3*n ≤ 8*m-11 := by sorry

theorem firstHosts : firstLinear 7 = 15 ∧ firstLinear 8 = 17 ∧
    (∀ j, 3 ≤ j → j ≤ 6 → firstLinear j = 2*j) := by sorry

def excess (m n : Nat) := (m-2)*(2*n-twiceT m)/2

theorem earlyColors (hs : earlyAvoid c m) :
    chooseTwo (2*m-3)+2+excess m n ≤ UsesColors c := by sorry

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

theorem earlyConnected (hs : earlyAvoid c m) : connectedRep c := by sorry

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
    HasRainbowCopy c (D m) := by sorry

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
    3*(2*m-3) < 4*P.length ∧ 4*(2*m-3-P.length) < 2*m-3 := by sorry

-- Lines 1866–1949. Scaled integer endpoint estimates avoid rounding.
def twiceBlockGap (m n l : Nat) : Int :=
  ((l : Int)+1)*(4*(m : Int)-8-l) - 4*((n : Int)-2*m+4) - 2*(l : Int)*(n-(2 : Int)*m+4+l)

theorem largerBlockGap (hs : early m n) {l : Nat} (hl : 4*l ≤ 2*m-3) :
    0 ≤ twiceBlockGap m n l := by sorry

theorem largerBlock (hb : EarlyBlock c m G P B) (hl : P.length < card B) :
    UsesColors c ≤ chooseTwo (2*m-3) ∨ UsesColors c ≤ L m n := by sorry

def twiceBlockExcess (m n l : Nat) : Int :=
  2*((l : Int)+2)*(n-(2 : Int)*m+3+l) - l*(4*(m : Int)-7-l)

theorem shortBlockEstimate (hb : EarlyBlock c m G P B) (he : card B = P.length)
    (hl : P.length < 2*m-3) :
    2*(UsesColors c - (chooseTwo (2*m-3) : Int)) ≤ twiceBlockExcess m n (2*m-3-P.length) := by sorry

theorem shortBlockGap (hs : early m n) {l : Nat} (h1 : 1 ≤ l) (h2 : 4*l ≤ 2*m-3) :
    twiceBlockExcess m n l < 2*(2 + (excess m n : Int)) := by sorry

theorem fullBlock (hb : EarlyBlock c m G P B) (he : card B = P.length)
    (hl : P.length = 2*m-3) :
    missing G B ≤ 2*(n-(2*m-3))-2 ∧ HasRainbowCopy c (D m) := by sorry

theorem earlyD (hs : early m n) : antiRamsey n (D m) ≤ max (K m) (L m n) := by sorry

theorem throughFirst (hm : 3 ≤ m) (hn : 2*m ≤ n) (hb : n ≤ firstLinear m) :
    antiRamsey n (D m) ≤ antiRamsey n (matching m) := by sorry

theorem baseD (hm : 3 ≤ m) : antiRamsey (firstLinear m) (D m) = L m (firstLinear m) := by sorry

theorem stepD (hm : 3 ≤ m) (hn : firstLinear m < n)
    (ih : antiRamsey (n-1) (D m) ≤ L m (n-1)) : antiRamsey n (D m) ≤ L m n := by sorry

theorem nonspanningD (hm : 3 ≤ m) (hn : 2*m < n) :
    antiRamsey n (D m) ≤ max (K m) (L m n) := by sorry

-- Theorem 4.1, including m = 1.
theorem oneEdgeCase {F : List Nat} (hf : allEven F) (hs : F.sum = 2) (h2 : 2 ∈ F) :
    F = matching 1 := by sorry

theorem isolatedForest {F : List Nat} (hf : allEven F) (hs : F.sum = 2*m) (h2 : 2 ∈ F)
    (hn : 2*m ≤ n) : antiRamsey n F = antiRamsey n (matching m) := by sorry

end
end EvenForest
