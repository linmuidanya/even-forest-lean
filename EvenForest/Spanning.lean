import EvenForest.LongPath

namespace EvenForest

open Classical
noncomputable section
variable {n m : Nat}

/- §4.1, lines 1585–1639. Ghalavand's directed argument is reproduced here.
   A digraph permits opposite arcs. Loops are explicitly excluded. -/
abbrev Digraph (m : Nat) := Fin m → Fin m → Prop
def loopless (A : Digraph m) := ∀ x, ¬ A x x
def arcs (A : Digraph m) (S : VSet m) :=
  ((List.finRange m).map fun i =>
    card (n := m) (fun j => S i ∧ S j ∧ A i j ∧ i ≠ j)).sum
def dipath (A : Digraph m) (p : WalkList m) :=
  p ≠ [] ∧ p.Nodup ∧ ∀ i x y, p[i]? = some x → p[i+1]? = some y → A x y
def dLongest (A : Digraph m) (p : WalkList m) :=
  dipath A p ∧ ∀ q, dipath A q → q.length ≤ p.length
def dHamiltonian (A : Digraph m) (S : VSet m) :=
  ∃ p, dipath A p ∧ verts p = S ∧ ∃ x y, p.head? = some x ∧ p.getLast? = some y ∧ A y x
def dCap (m : Nat) := (antiRamsey (2*m) (matching m) - m)/2

def labels (G : Graph (2*m)) (x y : Fin m → Fin (2*m)) :=
  (∀ i, adj G (x i) (y i)) ∧ ((List.finRange m).flatMap fun i => [x i,y i]).Nodup
def linkArcs (G : Graph (2*m)) (x y : Fin m → Fin (2*m)) : Digraph m :=
  fun i j => i ≠ j ∧ adj G (y i) (x j)

variable {A : Digraph m} {p : WalkList m} {G : Graph (2*m)} {c : Coloring (2*m)}

theorem orientMatching (hm : 3 ≤ m) (hg : copyIn G (matching m)) :
    ∃ x y, labels G x y ∧ size G ≤ m + 2*arcs (linkArcs G x y) (allV m) := by sorry

theorem arcThreshold (hm : 3 ≤ m) :
    dCap m = if m = 3 then 1 else if m = 4 then 5 else if m = 5 then 10 else (m-2)^2 := by sorry

theorem shortDirected (hl : loopless A) (hp : dLongest A p) (hy : p.length ≤ 2)
    (hm : 3 ≤ m) (hr : p.length ≤ m-2) :
    (p.length = 1 → arcs A (allV m) = 0) ∧ 4*arcs A (allV m) ≤ m^2 := by sorry

theorem directedCycleCase (hl : loopless A) (hp : dLongest A p) (hy : 3 ≤ p.length)
    (hr : p.length ≤ m-2) (hc : dHamiltonian A (verts p)) :
    arcs A (allV m) ≤ (m-2)^2 := by sorry

theorem directedOpenCase (hl : loopless A) (hp : dLongest A p) (hy : 3 ≤ p.length)
    (hr : p.length ≤ m-2) (hc : ¬ dHamiltonian A (verts p)) :
    arcs A (verts p) ≤ (p.length-1)^2 ∧
      arcs A (allV m) + (p.length-2)*(m-p.length-2) ≤ (m-2)^2+1 := by sorry

theorem missingArcStar (hl : loopless A) {S : VSet m} (hs : 4 ≤ card S)
    (hc : ¬ dHamiltonian A S) (he : arcs A S = (card S-1)^2) :
    ∃ v, S v ∧ ((∀ x y, S x → S y → x ≠ y → ¬ A x y → x = v) ∨
      (∀ x y, S x → S y → x ≠ y → ¬ A x y → y = v)) := by sorry

theorem directedEqualityCase (hl : loopless A) (hp : dLongest A p) (hy : 4 ≤ p.length)
    (hr : p.length+2 = m) (hc : ¬ dHamiltonian A (verts p)) :
    arcs A (allV m) ≤ (m-2)^2 := by sorry

theorem directedBound (hm : 3 ≤ m) (hl : loopless A)
    (hp : ¬ ∃ p, dipath A p ∧ p.length = m-1) : arcs A (allV m) ≤ dCap m := by sorry

theorem directedLift (hm : 3 ≤ m) (hr : rep c G) {x y : Fin m → Fin (2*m)}
    (hl : labels G x y) (hp : dipath (linkArcs G x y) p) (hs : p.length = m-1) :
    HasRainbowCopy c (D m) := by sorry

theorem spanningD (hm : 3 ≤ m) :
    antiRamsey (2*m) (D m) ≤ antiRamsey (2*m) (matching m) := by sorry

end
end EvenForest
