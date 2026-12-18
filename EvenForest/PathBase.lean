import EvenForest.LongPath

namespace EvenForest

open Classical
noncomputable section
variable {n m : Nat}

/- Appendix A, lines 2001–2133. Yuan's even-path formula, initial orders. -/
def pathColors (m n : Nat) := max (C m+1) (L m n+2)
def pathStart (m : Nat) := if m = 3 then 6 else pairStart m
def pathTrial (c : Coloring n) (m : Nat) :=
  3 ≤ m ∧ 2*m ≤ n ∧ UsesColors c = pathColors m n ∧ avoids c [2*m]
def initialTrial (c : Coloring n) (m : Nat) := pathTrial c m ∧ n ≤ pathStart m
def equalityTrial (c : Coloring n) (m : Nat) :=
  initialTrial c m ∧ 4 ≤ m ∧ 5*m-3 ≤ 2*n ∧ UsesColors c = L m n+2

variable {c : Coloring n} {G : Graph n} {S X Y : VSet n} {x y : Fin n}

-- The outside edges get two fresh colors, both used.
def pathColor (S : VSet n) (f : Edge n) : Coloring n :=
  fun e => if meets S e then edgeCode e else if e = f then 1 else 0

theorem pathConstruction (hm : 3 ≤ m) (hn : 2*m ≤ n) (hs : card S = m-2)
    {f : Edge n} (hf : endsIn (outside S) f) :
    UsesColors (pathColor S f) = L m n+1 ∧ avoids (pathColor S f) [2*m] := by sorry

theorem pathLower (hm : 3 ≤ m) (hn : 2*m ≤ n) :
    max (C m) (L m n+1) ≤ antiRamsey n [2*m] := by sorry

-- Two configurations, lines 2024–2031.
def denseCore (G : Graph n) (m : Nat) :=
  ∃ S, card S = 2*m-2 ∧ missing G S ≤ 2*m-6

theorem incidentChoice (hs : card S + 2 ≤ n) (hi : 1 ≤ card S)
    (hq : chooseTwo (card S)+2 ≤ UsesColors c) :
    ∃ x y z i j, ¬ S x ∧ ¬ S y ∧ S z ∧ hostColor c x y i ∧ hostColor c y z j ∧ i ≠ j ∧
    (i ∉ colors c (induced (complete n) S) ∨ j ∉ colors c (induced (complete n) S)) := by sorry

theorem denseCorePath (hm : 3 ≤ m) (hn : 2*m ≤ n) (hr : rep c G)
    (hq : C m+1 ≤ UsesColors c) (hc : denseCore G m) : HasRainbowCopy c [2*m] := by sorry

theorem balancedCycle {t : Nat} (ht : 2 ≤ t) (ha : apart X Y)
    (hx : card X = t) (hy : card Y = t) (hd : t*t ≤ size (bipart G X Y) + (t-2)) :
    hasCycle (bipart G X Y) (unionV X Y) (2*t) := by sorry

theorem nearBipartitePath (hm : 3 ≤ m) (hr : rep c G)
    (hb : nearBipartite G (allV n) (m-1) (m+1) (m-3)) :
    HasRainbowCopy c [2*m] := by sorry

-- Internal graphs in a minimizing partition, lines 2034–2083.
structure PathPart (c : Coloring n) (m : Nat) (T : Parts n) (G : Graph n)
    (S : VSet n) (p : Nat) : Prop where
  trial : initialTrial c m
  internal : internalRep c T G
  few : crossCount c T + 2 ≤ T.length
  part : S ∈ T
  path : hasPath G S p
  longest : ∀ B ∈ T, ∀ Q, pathOn G B Q → Q.length ≤ p

variable {T : Parts n} {p : Nat}

theorem pathPartRange (hp : PathPart c m T G S p) :
    m ≤ p ∧ p ≤ 2*m-2 ∧
    ∀ B ∈ T, B ≠ S → ∀ Q, pathOn G B Q → Q.length ≤ 2*m-1-p := by sorry

theorem fullPathPart (hp : PathPart c m T G S p) (he : p = 2*m-2) :
    (card S = p → denseCore G m) ∧
    (p < card S → UsesColors c ≤ max (C m) (L m n)) := by sorry

def star (G : Graph n) (S : VSet n) :=
  ∃ v, S v ∧ (∀ x, S x → x ≠ v → adj G x v) ∧ independent G (without S v)

theorem longestThreeStar (hg : connected G S) (hs : 3 < card S)
    (hp : hasPath G S 3) (hn : ¬ hasPath G S 4) :
    star G S ∧ countIn G S = card S-1 := by sorry

theorem shorterPathPart (hp : PathPart c m T G S p) (hm : m ≤ p) (hl : p < 2*m-2) :
    2*(countIn G (outside S) + crossCount c T + 1) ≤ (2*m-2-p+1)*(n-card S) ∧
    UsesColors c ≤ max (C m) (L m n) := by sorry

theorem pathConnected (ht : initialTrial c m) : connectedRep c := by sorry

-- Exceptional case m = 3, n = 6, line 2087.
def pathMaximal (G : Graph n) :=
  ¬ hasPath G (allV n) n ∧
    ∀ e, ¬ G e → hasPath (fun f => G f ∨ f = e) (allV n) n

theorem sixClosure {R H : Graph 6} (hc : connected R (allV 6)) (he : size R = 8)
    (hr : subgraph R H) (hh : pathMaximal H) :
    denseCore R 3 ∨ ∃ B, card B = 4 ∧ (∀ v, B v → deg R v ≤ 2) ∧ countIn R B ≤ 1 := by sorry

theorem sixLowFour {d : Coloring 6} {R : Graph 6} (hr : rep d R) (he : size R = 8)
    {B : VSet 6} (hb : card B = 4) (hl : ∀ v, B v → deg R v ≤ 2) (hi : countIn R B ≤ 1) :
    HasRainbowCopy d [6] := by sorry

theorem pathSix : antiRamsey 6 [6] ≤ 7 := by sorry

-- Stability and equality, lines 2090–2133.
def leaves (G : Graph n) (S : VSet n) : VSet n := fun v => S v ∧ degreeIn G S v = 1

theorem coneBound (hg : connected G (allV n)) (hn : 2*m ≤ n) (hm : 4 ≤ m)
    (hp : ¬ hasPath G (allV n) (2*m)) :
    twoConnected (cone G) (allV (n+1)) ∧ circBelow (cone G) (allV (n+1)) (2*m+1) ∧
      size (cone G) = size G+n := by sorry

theorem coneBipartite (hm : 4 ≤ m) (hr : rep c G)
    (hb : nearBipartite (cone G) (allV (n+1)) m (m+1) (m-3)) :
    HasRainbowCopy c [2*m] := by sorry

theorem strictStability (ht : initialTrial c m) (hm : 4 ≤ m) (hr : rep c G)
    (hg : connected G (allV n)) (hs : stability (n+1) (2*m+1) < size (cone G)) :
    nearBipartite (cone G) (allV (n+1)) m (m+1) (m-3) ∨
    (n-2*m+2 ≤ card (leaves G (allV n)) ∧ denseCore G m) := by sorry

theorem onlyEquality (ht : initialTrial c m) (hm : 4 ≤ m) :
    equalityTrial c m ∧ 2*m < n ∧ UsesColors c+n = stability (n+1) (2*m+1) := by sorry

def thinEdge (G : Graph n) (m : Nat) (x y : Fin n) := adj G x y ∧ common G x y ≤ m-4

theorem afterContraction (ht : equalityTrial c m) (hr : rep c G) (hg : connected G (allV n))
    (he : thinEdge G m x y) :
    let H := contract G x y
    let B := without (allV n) y
    connected H B ∧ ¬ hasPath H B (2*m) ∧ L m (n-1)+2 < countIn H B ∧
    stability n (2*m+1) < countIn H B + (n-1) := by sorry

theorem contractionLeaves (ht : equalityTrial c m) (hr : rep c G) (hg : connected G (allV n))
    (he : thinEdge G m x y) :
    n-2*m+1 ≤ card (leaves (contract G x y) (without (allV n) y)) ∧
    ∃ v, deg G v ≤ 2 ∧ (m = 4 → deg G v ≤ 1) := by sorry

theorem secondContraction (ht : equalityTrial c m) (hr : rep c G) (hg : connected G (allV n))
    (hl : deg G x ≤ 2) (h4 : m = 4 → deg G x ≤ 1) :
    ∃ v, thinEdge G m v x ∧ ∃ S, ¬ S x ∧ card S = 2*m-2 ∧
      missing (contract G v x) S ≤ n-2*m+1 ∧ missing G S ≤ 2*m-6 := by sorry

theorem triangleLower (ht : equalityTrial c m) (hr : rep c G) (hg : connected G (allV n))
    (he : adj G x y) : m-3 ≤ common G x y := by sorry

theorem allCommon (ht : equalityTrial c m) (hr : rep c G) (hg : connected G (allV n))
    (hne : x ≠ y) : m-3 ≤ common G x y := by sorry

end
end EvenForest
