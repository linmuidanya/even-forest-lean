import EvenForest.Cycles

namespace EvenForest

open Classical
noncomputable section
variable {n m : Nat}

/- Theorem 3.1. Assemble the critical cases before induction. -/
variable {a b : Nat} {c : Coloring n}

theorem fiveBase (hc : critical c a b 5) : HasRainbowCopy c (pair a b) := by sorry

theorem sixBase (hc : critical c a b 6) : HasRainbowCopy c (pair a b) := by sorry

theorem oddBase (hc : critical c a b m) (ho : m%2 = 1) :
    HasRainbowCopy c (pair a b) := by sorry

theorem evenBase (hc : critical c a b m) (he : m%2 = 0) :
    HasRainbowCopy c (pair a b) := by sorry

theorem pairBase (ha : 2 ≤ a) (hb : 2 ≤ b) (hs : a+b = m) (hm : 5 ≤ m) :
    antiRamsey (pairStart m) (pair a b) ≤ L m (pairStart m) := by sorry

-- §1.3 and §3 lines 1036–1067.
theorem cheapDeletion (ha : 2 ≤ a) (hb : 2 ≤ b) (hs : a+b = m) (hn : 2*m ≤ n)
    (hf : avoids c (pair a b)) : ∃ v, lose c v ≤ m-2 := by sorry

theorem pairStep (ha : 2 ≤ a) (hb : 2 ≤ b) (hs : a+b = m) (hm : 5 ≤ m)
    (hn : pairStart m < n) (ih : antiRamsey (n-1) (pair a b) ≤ L m (n-1)) :
    antiRamsey n (pair a b) ≤ L m n := by sorry

theorem twoPaths (ha : 2 ≤ a) (hb : 2 ≤ b) (hs : a+b = m) (hn : 2*m ≤ n) :
    antiRamsey n (pair a b) = max (C m) (L m n) := by sorry

end
end EvenForest
