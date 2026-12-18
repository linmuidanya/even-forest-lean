import EvenForest.Inputs

namespace EvenForest

open Classical
noncomputable section
variable {n m : Nat}

/- §3.2. The maximizing representative and the outside-path alternatives.
   Some of these statements also serve §4.2 and Appendix A. -/
variable {a b : Nat} {c : Coloring n} {G : Graph n} {B : VSet n} {P Q : WalkList n}

def largestRepComponent (c : Coloring n) (G : Graph n) (B : VSet n) :=
  rep c G ∧ component G (allV n) B ∧
    ∀ R S, rep c R → component R (allV n) S → card S ≤ card B

theorem maximizeComponent (hn : 0 < n) (c : Coloring n) :
    ∃ G B, largestRepComponent c G B := by sorry

theorem noSmallBridge (hm : 3 ≤ m) (hd : m-1 ≤ minDeg G)
    (hs : ∀ S, component G (allV n) S → card S ≤ 2*m-2) :
    ∀ e, ¬ bridge G e := by sorry

theorem largeComponent (hm : 3 ≤ m) (hn : 2*m ≤ n) (hd : everyMin c (m-1))
    (hmax : largestRepComponent c G B) : 2*m-1 ≤ card B := by sorry

theorem longestInComponent (hm : 3 ≤ m) (hd : m-1 ≤ minDeg G)
    (hc : component G (allV n) B) (hs : 2*m-1 ≤ card B) :
    hasPath G B (2*m-1) := by sorry

-- Lemma 3.4, lem-min-deg-force-long-path
theorem forceLongPath (hm : 3 ≤ m) (hn : 2*m ≤ n) (hd : everyMin c (m-1)) :
    ∃ R, rep c R ∧ hasPath R (allV n) (2*m-1) := by sorry

def longIn (G : Graph n) (P : WalkList n) (m : Nat) :=
  pathOn G (allV n) P ∧ P.length = 2*m-1
def pairOutside (c : Coloring n) (G : Graph n) (P Q : WalkList n) (a b : Nat) :=
  2 ≤ a ∧ a ≤ b ∧ 2*(a+b) ≤ n ∧ rep c G ∧ a+b-1 ≤ minDeg G ∧
    avoids c (pair a b) ∧ longIn G P (a+b) ∧ longest G (outside (verts P)) Q

-- Lines 1427–1446. The even positions are alternate P 1.
theorem outsidePositions (hs : pairOutside c G P Q a b) :
    1 ≤ Q.length ∧ Q.length < 2*a ∧ ∀ x, endpoint Q x →
      deg G x = a+b-1 ∧ neighbors G x = unionV (without (verts Q) x) (alternate P Q.length) := by sorry

theorem singletonComplete (hs : pairOutside c G P Q a b) (hr : Q.length = 1) :
    independent G (outside (verts P)) ∧
      ∀ x y, alternate P 1 x → ¬ alternate P 1 y → adj G x y := by sorry

theorem completeCrossPath (hm : 4 ≤ m) (hn : 2*m ≤ n) (hg : rep c G)
    (hs : card B = m-1) (hc : ∀ x y, B x → ¬ B y → adj G x y) :
    HasRainbowCopy c [2*m] := by sorry

-- Lines 1448–1460. Shared center and three disjoint wings.
def threeCliques (G : Graph n) (m : Nat) :=
  ∃ (x : Fin n) (A B C' : VSet n), apart A B ∧ apart A C' ∧ apart B C' ∧
    ∀ T ∈ [A,B,C'], ¬ T x ∧ card T = m-1 ∧ clique G (fun y => T y ∨ y = x)

theorem insertOutside (hs : pairOutside c G P Q a b) (hr : 2 ≤ Q.length)
    (hg : 2 ≤ a+b-Q.length) : hasPath G (allV n) (2*(a+b)) := by sorry

theorem balancedWings (hs : pairOutside c G P Q a b) (hr : 2 ≤ Q.length)
    (hg : a+b-Q.length < 2) :
    Q.length = a+b-1 ∧ a = b ∧ threeCliques G (a+b) := by sorry

theorem wingsPair (hm : 4 ≤ m) (hr : rep c G) (hw : threeCliques G m) :
    HasRainbowCopy c [m,m] := by sorry

-- Lemma 3.5, lem-long-path-splitting
theorem splitLongPath (ha : 2 ≤ a) (hb : 2 ≤ b) (hs : a+b = m) (hn : 2*m ≤ n)
    (hd : everyMin c (m-1)) : HasRainbowCopy c (pair a b) := by sorry

/- §4.2. The reserved edge is a host edge. -/
theorem reservePositions (hm : 3 ≤ m) (hn : 2*m < n) (hr : rep c G)
    (hd : m-1 ≤ minDeg G) (hp : longIn G P m) (hf : avoids c (D m)) :
    independent G (outside (verts P)) ∧
    ∀ x, x ∉ P → neighbors G x = alternate P 1 := by sorry

theorem replaceOddEndpoint (hm : 3 ≤ m) (hr : rep c G) (hp : longIn G P m)
    {x y v : Fin n} (hv : P.head? = some v) (hx : x ∉ P) (hy : y ∉ P) (hne : x ≠ y)
    (ha : ∀ z, alternate P 1 z → adj G x z) :
    ∃ Q, pathOn G (allV n) Q ∧ Q.length = 2*m-2 ∧ v ∉ Q ∧ y ∉ Q ∧
      ∀ i, hostColor c v y i → i ∉ colors c (pathGraph Q) := by sorry

-- Lemma 4.2, lines 1963–1972, strict inequality in the host order.
theorem forceD (hm : 3 ≤ m) (hn : 2*m < n) (hd : everyMin c (m-1)) :
    HasRainbowCopy c (D m) := by sorry

end
end EvenForest
