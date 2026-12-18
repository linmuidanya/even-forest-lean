import Lean

/-!
# Anti-Ramsey numbers of even-order linear forests

Theorem 1.1 and both branches are proved in EvenForest.Main. Path order counts vertices.
All pattern copies in the complete host are non-induced.
-/

namespace EvenForest

/-- One undirected edge, stored in increasing vertex order. -/
abbrev Edge (n : Nat) := { p : Fin n × Fin n // p.1.val < p.2.val }

def completeEdges (n : Nat) : List (Edge n) :=
  (List.finRange n).flatMap fun u =>
    (List.finRange n).filterMap fun v =>
      if h : u.val < v.val then some ⟨(u, v), h⟩ else none

def edgeBetween {n : Nat} (u v : Fin n) : List (Edge n) :=
  if h : u.val < v.val then [⟨(u, v), h⟩]
  else if h : v.val < u.val then [⟨(v, u), h⟩]
  else []

def pathEdges {n : Nat} : List (Fin n) → List (Edge n)
  | u :: v :: vs => edgeBetween u v ++ pathEdges (v :: vs)
  | _ => []

/-- The list contains one vertex order for each component of the pattern. -/
def IsCopy {n : Nat} (orders : List Nat) (paths : List (List (Fin n))) : Prop :=
  paths.map List.length = orders ∧ paths.flatten.Nodup

abbrev Coloring (n : Nat) := Edge n → Nat

def HasRainbowCopy {n : Nat} (c : Coloring n) (orders : List Nat) : Prop :=
  ∃ paths : List (List (Fin n)),
    IsCopy orders paths ∧ ((paths.flatMap pathEdges).map c).Nodup

def UsesColors {n : Nat} (c : Coloring n) : Nat :=
  ((completeEdges n).map c).eraseDups.length

/-- Maximum number of colors in a coloring with no rainbow copy.
The scan includes all possible color counts, since K_n has at most n² edges.
It returns zero when there is no avoiding coloring. -/
noncomputable def antiRamsey (n : Nat) (orders : List Nat) : Nat := by
  classical
  exact (List.range (n * n + 1)).foldl (fun best q =>
    if ∃ c : Coloring n, UsesColors c = q ∧ ¬ HasRainbowCopy c orders
    then max best q else best) 0

def IsEvenLinearForest (orders : List Nat) : Prop :=
  2 ≤ orders.length ∧ ∀ k ∈ orders, 2 ≤ k ∧ k % 2 = 0

def chooseTwo (n : Nat) : Nat := n * (n - 1) / 2

def K (m : Nat) : Nat := chooseTwo (2 * m - 3) + 1

def C (m : Nat) : Nat := chooseTwo (2 * m - 2) + 1

def L (m n : Nat) : Nat := (m - 2) * n + 1 - chooseTwo (m - 1)

/-- The value for an m-edge matching, on the domain (2 ≤ m), (2m ≤ n). -/
def matchingValue (n m : Nat) : Nat :=
  if m = 2 then
    if n = 4 then 3 else 1
  else if n = 2 * m then
    if m ≤ 6 then L m n else K m + 1
  else max (K m) (L m n)

end EvenForest
