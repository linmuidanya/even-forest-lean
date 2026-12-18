import EvenForest.PathBase

namespace EvenForest

open Classical
noncomputable section
variable {n m : Nat}

/- Appendix A, lines 2135–2176. Write r = m - 2. -/
def full (G : Graph n) (X : VSet n) (v : Fin n) :=
  ∀ x, X x → adj G x v
def nonfull (G : Graph n) (X : VSet n) : VSet n :=
  fun y => ¬ X y ∧ ¬ full G X y
def onlyMiss (G : Graph n) (X : VSet n) (y a : Fin n) :=
  X a ∧ ∀ z, X z → (adj G y z ↔ z ≠ a)

structure LowVertex (c : Coloring n) (G : Graph n) (m : Nat) (x : Fin n) : Prop where
  trial : equalityTrial c m
  repr : rep c G
  conn : connected G (allV n)
  low : deg G x = m-2

variable {c : Coloring n} {G : Graph n} {x a : Fin n} {X Y : VSet n} {r : Nat}

theorem lowStructure (hl : LowVertex c G m x) :
    let U := neighbors G x
    let V := outside U
    clique G U ∧ m-2+5 ≤ card V ∧ (∀ v, V v → m-3 ≤ degreeIn G (fun t => U t ∨ t = v) v) ∧
      countIn G V = 3 + card (nonfull G U) ∧ full G U x ∧ degreeIn G V x = 0 := by sorry

/- Hall observation. Paths are already ordered and oriented. The graph R can be
   a representative after exchanging an edge for the host edge xy. -/
def gap (R : Graph n) (U : VSet n) (ps : List (WalkList n)) (i : Nat) : VSet n :=
  fun v => U v ∧ ∃ P Q x y, ps[i]? = some P ∧ ps[i+1]? = some Q ∧
    P.getLast? = some x ∧ Q.head? = some y ∧ adj R x v ∧ adj R y v

def pieces (R : Graph n) (V : VSet n) (ps : List (WalkList n)) (k s : Nat) :=
  ps.length = k ∧ ps.flatten.length = s ∧ ps.flatten.Nodup ∧
    ∀ P ∈ ps, pathOn R V P

def goodGaps (R : Graph n) (U : VSet n) (ps : List (WalkList n)) (r : Nat) :=
  (∀ i, i < r → r-2 ≤ card (gap R U ps i)) ∧
    ∃ i j, i < r ∧ j < r ∧ i ≠ j ∧ r-1 ≤ card (gap R U ps i) ∧
      r-1 ≤ card (gap R U ps j) ∧ unionV (gap R U ps i) (gap R U ps j) = U

def assembly (c : Coloring n) (X : VSet n) (r : Nat) :=
  ∃ R ps, rainbow c R ∧ pieces R (outside X) ps (r+1) (r+4) ∧ goodGaps R X ps r

theorem gapSelection {ps : List (WalkList n)} (hr : 2 ≤ r) (hu : card X = r)
    (hg : goodGaps G X ps r) :
    ∃ f : Fin r → Fin n, (∀ i, gap G X ps i.val (f i)) ∧ ∀ i j, f i = f j → i = j := by sorry

theorem hallAssembly (hr : 2 ≤ r) (hu : card X = r) (ha : assembly c X r) :
    HasRainbowCopy c [2*r+4] := by sorry

-- P₄ branch. Lines 2155–2161, including the exceptional six vertices.
theorem fourObstruction (hl : LowVertex c G m x)
    (hp : hasPath G (outside (neighbors G x)) 4) :
    let U := neighbors G x
    let V := outside U
    assembly c U (m-2) ∨ ∃ a, U a ∧ (∀ y, V y → y ≠ x → onlyMiss G U y a) ∧
      countIn G (without V x) = card V+2 := by sorry

theorem sixNineEdges (hs : card Y = 6) (he : 9 ≤ countIn G Y) : hasPath G Y 5 := by sorry

theorem fourEdgeForest (hl : LowVertex c G m x)
    (hp : hasPath G (outside (neighbors G x)) 4)
    (he : countIn G (without (outside (neighbors G x)) x) = card (outside (neighbors G x))+2) :
    ∃ ps, pieces G (without (outside (neighbors G x)) x) ps (m-3) (m+1) := by sorry

theorem fourFinish (hl : LowVertex c G m x) (hp : hasPath G (outside (neighbors G x)) 4) :
    HasRainbowCopy c [2*m] := by sorry

-- The P₄-free branches, lines 2163–2173.
def isMatching (G : Graph n) (Y : VSet n) := ∀ y, Y y → degreeIn G Y y ≤ 1
def forkAndEdge (G : Graph n) (Y : VSet n) :=
  ∃ P Q, pathOn G Y P ∧ P.length = 3 ∧ pathOn G Y Q ∧ Q.length = 2 ∧ apart (verts P) (verts Q)
def active (G : Graph n) (Y : VSet n) : VSet n :=
  fun y => Y y ∧ 0 < degreeIn G Y y
def triangle (G : Graph n) (B : VSet n) := card B = 3 ∧ clique G B

theorem noFourClassification (hp : ¬ hasPath G Y 4) :
    (∀ B, component G Y B → card B = 1 ∨ star G B ∨ triangle G B) ∧
    (isMatching G Y ∨ forkAndEdge G Y ∨ star G (active G Y) ∨ triangle G (active G Y)) := by sorry

theorem matchingAssembly (hl : LowVertex c G m x) (hm : isMatching G (outside (neighbors G x))) :
    assembly c (neighbors G x) (m-2) := by sorry

theorem forkAssembly (hl : LowVertex c G m x) (hp : ¬ hasPath G (outside (neighbors G x)) 4)
    (hf : forkAndEdge G (outside (neighbors G x))) :
    assembly c (neighbors G x) (m-2) := by sorry

theorem starTriangleAssembly (hl : LowVertex c G m x)
    (hs : star G (active G (outside (neighbors G x))) ∨
      triangle G (active G (outside (neighbors G x)))) :
    let U := neighbors G x
    ∃ y e ps, ¬ U y ∧ full G U y ∧ e ∈ edgeBetween x y ∧
      pieces (swapIn c G e) (outside U) ps (m-1) (m+2) ∧
      goodGaps (swapIn c G e) U ps (m-2) := by sorry

theorem equalityMin (ht : equalityTrial c m) (hr : rep c G) (hg : connected G (allV n)) :
    m-1 ≤ minDeg G := by sorry

end
end EvenForest
