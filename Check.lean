import EvenForest

/-! Run with `lake env lean Check.lean` at the project root after `lake build`.
    Report the main conclusions and reject any unexpected transitive axiom. -/
open Lean EvenForest

#print axioms fklvStability
#print axioms kopylovCycle
#print axioms antiRamsey_matching
#print axioms yuanEvenPath
#print axioms twoPaths
#print axioms antiRamsey_has_isolated_edge
#print axioms antiRamsey_no_isolated_edge
#print axioms classification
#print axioms antiRamsey_even_linear_forest

run_cmd do
  for name in [``matchingSpanning, ``matchingNonspanning, ``antiRamsey_matching,
               ``twoEdgeClassification, ``partitionFormula, ``spanningCriterion,
               ``kopylovCycle, ``fklvStability, ``fangTwoFours, ``yuanEvenPath,
               ``twoPaths, ``isolatedSpanning, ``isolatedPropagation,
               ``antiRamsey_has_isolated_edge, ``antiRamsey_no_isolated_edge,
               ``classification, ``antiRamsey_even_linear_forest] do
    for ax in ← collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} uses unexpected axiom {ax}"

-- Check the maximum-avoiding convention and the spanning exception.
#guard [matchingValue 4 2, matchingValue 5 2, matchingValue 14 7,
        matchingValue 15 7, matchingValue 17 8] == [3, 1, 57, 61, 82]
