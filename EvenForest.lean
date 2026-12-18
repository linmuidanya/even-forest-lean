import EvenForest.Pairs
import EvenForest.Blocks

/-! Theorem 1.1 and the original public statements. See COVERAGE.md. -/
namespace EvenForest

theorem isolatedLower (n m : Nat) (F : List Nat) (hf : IsEvenLinearForest F)
    (hs : F.sum = 2*m) (hn : 2*m ≤ n) :
    antiRamsey n (matching m) ≤ antiRamsey n F :=
  monotoneAR (sandwich hf.2 hs).1 (by omega)

/-- The matching comparison for two components of order two, including the exceptional host. -/
theorem twoEdgeClassification (n : Nat) (F : List Nat) (hf : IsEvenLinearForest F)
    (hs : F.sum = 4) (hn : 4 ≤ n) :
    antiRamsey n F = if n = 4 then 3 else 1 := by
  rw [onlyTwoEdges hf hs]
  split
  · subst n; exact twoEdgesFour
  exact twoEdgesLarger (by omega)

/-- Main result, when no component is a single edge. -/
theorem antiRamsey_no_isolated_edge
    (n m : Nat) (orders : List Nat)
    (hF : IsEvenLinearForest orders) (hOrder : orders.sum = 2 * m)
    (hn : 2 * m ≤ n) (hNoEdge : 2 ∉ orders) :
    antiRamsey n orders = max (C m) (L m n) := by
  obtain ⟨a,b,ha,hb,hs,ht⟩ := splitExists hF hOrder hNoEdge
  apply Nat.le_antisymm _ (noEdgeLower hF hOrder hn hNoEdge)
  rw [← twoPaths ha (by omega) hs hn]
  exact monotoneAR (concatenate ht) (by simp [pair];omega)

/-- Main result, when a single edge occurs as a component. -/
theorem antiRamsey_has_isolated_edge
    (n m : Nat) (orders : List Nat)
    (hF : IsEvenLinearForest orders) (hOrder : orders.sum = 2 * m)
    (hn : 2 * m ≤ n) (hEdge : 2 ∈ orders) :
    antiRamsey n orders = antiRamsey n (List.replicate m 2) := by
  exact isolatedForest hF.2 hOrder hEdge hn

/-- The two cases in a single statement. -/
theorem antiRamsey_even_linear_forest
    (n m : Nat) (orders : List Nat)
    (hF : IsEvenLinearForest orders) (hOrder : orders.sum = 2 * m)
    (hn : 2 * m ≤ n) :
    antiRamsey n orders =
      if 2 ∈ orders then matchingValue n m else max (C m) (L m n) := by
  split
  · rename_i h
    have := sumLower (F := orders) (k := 2) fun i hi => (hF.2 i hi).1
    have := hF.1
    rw [antiRamsey_has_isolated_edge n m orders hF hOrder hn h]
    exact antiRamsey_matching n m (by omega) hn
  exact antiRamsey_no_isolated_edge n m orders hF hOrder hn (by assumption)

-- The printed version compares to the matching number itself.
theorem classification (n m : Nat) (F : List Nat)
    (hF : IsEvenLinearForest F) (hOrder : F.sum = 2*m) (hn : 2*m ≤ n) :
    antiRamsey n F =
      if 2 ∈ F then antiRamsey n (matching m) else max (C m) (L m n) := by
  split
  · exact antiRamsey_has_isolated_edge n m F hF hOrder hn (by assumption)
  exact antiRamsey_no_isolated_edge n m F hF hOrder hn (by assumption)

end EvenForest
