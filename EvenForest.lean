import EvenForest.Pairs
import EvenForest.Blocks

/-! Theorem 1.1 and the original public statements. See COVERAGE.md. -/
namespace EvenForest

/-- Main result, when no component is a single edge. -/
theorem antiRamsey_no_isolated_edge
    (n m : Nat) (orders : List Nat)
    (hF : IsEvenLinearForest orders) (hOrder : orders.sum = 2 * m)
    (hn : 2 * m ≤ n) (hNoEdge : 2 ∉ orders) :
    antiRamsey n orders = max (C m) (L m n) := by sorry

/-- Main result, when a single edge occurs as a component. -/
theorem antiRamsey_has_isolated_edge
    (n m : Nat) (orders : List Nat)
    (hF : IsEvenLinearForest orders) (hOrder : orders.sum = 2 * m)
    (hn : 2 * m ≤ n) (hEdge : 2 ∈ orders) :
    antiRamsey n orders = antiRamsey n (List.replicate m 2) := by sorry

/-- The two cases in a single statement. -/
theorem antiRamsey_even_linear_forest
    (n m : Nat) (orders : List Nat)
    (hF : IsEvenLinearForest orders) (hOrder : orders.sum = 2 * m)
    (hn : 2 * m ≤ n) :
    antiRamsey n orders =
      if 2 ∈ orders then matchingValue n m else max (C m) (L m n) := by sorry

-- The printed version compares to the matching number itself.
theorem classification (n m : Nat) (F : List Nat)
    (hF : IsEvenLinearForest F) (hOrder : F.sum = 2*m) (hn : 2*m ≤ n) :
    antiRamsey n F =
      if 2 ∈ F then antiRamsey n (matching m) else max (C m) (L m n) := by sorry

end EvenForest
