import EvenForest.Stability

/-! The original inputs remain available here. These two stand-alone citations
    and the numerical consequence are outside the proof of Theorem 1.1.
    Import EvenForest.Main for the entirely checked proof. -/
namespace EvenForest

variable {n k q r : Nat}

-- Montellano-Ballesteros and Neumann-Lara.
theorem cycleFormula (hk : 3 ≤ k) (hn : k ≤ n) (hd : n = q*(k-1)+r) (hr : r < k-1) :
    cycleAR n k = q*chooseTwo (k-1)+chooseTwo r + (n+k-2)/(k-1) - 1 := by sorry

-- Exceptional orders, lines 1191–1216 and 1342–1377.
theorem cycleSmallValues :
    cycleAR 11 8 = 28 ∧ cycleAR 14 10 = 47 ∧ cycleAR 17 12 = 71 ∧ cycleAR 22 16 = 127 := by
  constructor
  · rw [cycleFormula (q := 1) (r := 4) (by decide) (by decide) (by decide) (by decide)];decide
  constructor
  · rw [cycleFormula (q := 1) (r := 5) (by decide) (by decide) (by decide) (by decide)];decide
  constructor
  · rw [cycleFormula (q := 1) (r := 6) (by decide) (by decide) (by decide) (by decide)];decide
  rw [cycleFormula (q := 1) (r := 7) (by decide) (by decide) (by decide) (by decide)]
  decide

-- Suzuki criterion. The proof of (3.2) uses partition uncrossing directly.
theorem suzukiForest (c : Coloring n) : n - rankColors c = colorDefect c := by sorry

end EvenForest
