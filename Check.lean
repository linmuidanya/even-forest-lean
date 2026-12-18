import EvenForest

/-! Run with `lake env lean Check.lean` at the project root after `lake build`.
    Report the main conclusions and reject any unexpected transitive axiom. -/
open Lean EvenForest

#check @classification
#check @classification_expanded
#check @classification_maximum
#check @antiRamsey_even_linear_forest
#check @antiRamsey_has_isolated_edge
#check @antiRamsey_no_isolated_edge
#check @antiRamsey_matching
#check @suzukiForest
#check @cycleFormula

#print axioms suzukiForest
#print axioms cycleFormula
#print axioms cycleSmallValues
#print axioms fklvStability
#print axioms kopylovCycle
#print axioms antiRamsey_matching
#print axioms yuanEvenPath
#print axioms twoPaths
#print axioms antiRamsey_has_isolated_edge
#print axioms antiRamsey_no_isolated_edge
#print axioms classification
#print axioms classification_expanded
#print axioms classification_maximum
#print axioms antiRamsey_even_linear_forest

-- Select by defining module so that private declarations, generated
-- auxiliaries, and declarations outside the namespace are covered too.
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  -- Check coverage against the project source tree too. This catches
  -- a new file that the root module forgot to import.
  let mut expected : Nat := 1
  for file in ← System.FilePath.walkDir "EvenForest" do
    if file.extension == some "lean" then
      let mod := (String.intercalate "." (file.withExtension "").components).toName
      if (env.getModuleIdx? mod).isNone then
        throwError "The entry point omits {mod}"
      expected := expected + 1
  let mut modules : Nat := 0
  let mut count : Nat := 0
  let mut bad : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`EvenForest).isPrefixOf mod then
      modules := modules + 1
      for info in data.constants do
        let name := info.name
        count := count + 1
        if info.isAxiom then
          throwError "Project axiom in {mod} named {name}"
        for ax in ← collectAxioms name do
          unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
            logError m!"{name} in {mod} uses unexpected axiom {ax}"
            bad := bad + 1
  if modules != expected then throwError "Expected {expected} project modules, got {modules}"
  if count == 0 then throwError "No project declarations found"
  logInfo m!"Inspected {count} declarations in {modules} project modules. Unexpected dependencies = {bad}."

-- Check the maximum-avoiding convention and the spanning exception.
#guard [matchingValue 4 2, matchingValue 5 2, matchingValue 14 7,
        matchingValue 15 7, matchingValue 17 8] == [3, 1, 57, 61, 82]
#guard [matchingValue 6 3, matchingValue 12 6, matchingValue 8 4,
        max (C 4) (L 4 8)] == [6, 39, 14, 16]
