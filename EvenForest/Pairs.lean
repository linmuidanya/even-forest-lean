import EvenForest.Cycles

namespace EvenForest

open Classical
noncomputable section
variable {n m : Nat}

/- Theorem 3.1. Assemble the critical cases before induction. -/
variable {a b : Nat} {c : Coloring n}

theorem fiveBase (hc : critical c a b 5) : HasRainbowCopy c (pair a b) := by
  have ⟨ha,hb,hs,_⟩ := hc
  by_cases h : ∃ v, 29 ≤ UsesColors c - lose c v
  · rcases fiveDeletion hc h with h'|h'
    · exact False.elim (oddObstruction hc rfl h')
    have : a = 2 := by omega
    have : b = 3 := by omega
    subst a b
    exact h'
  have hl : ∀ v, UsesColors c - lose c v ≤ 28 := fun v => by
    have hu : ¬ 29 ≤ UsesColors c - lose c v := fun hv => h ⟨v,hv⟩
    omega
  exact splitLongPath ha (by omega) hs (by rw [hc.2.2.2.2.1];decide) (fiveMin hc hl)

theorem sixBase (hc : critical c a b 6) : HasRainbowCopy c (pair a b) := by
  have ha := hc.1
  have hb := hc.2.1
  have hs := hc.2.2.1
  rcases sixComponent hc with h|⟨G,P,B,hr,hp,hc',hi,hb'⟩
  · exact False.elim (evenExchange hc rfl (by decide) h)
  apply rainbowContain (pairSub ha (by omega) hs)
  rcases hb' with h|h
  · have he : B = verts P := by
      apply funext
      intro v
      apply propext
      refine ⟨fun hv => ?_,hi v⟩
      apply Classical.byContradiction
      intro hn
      have := cardStrict hi hv hn
      rw [cardList hp.1.2.1,hp.2,h] at this
      omega
    subst B
    exact sixTen hc hr hp hc'
  exact (sixEleven hc hr hc' h).2.2

theorem oddBase (hc : critical c a b m) (ho : m%2 = 1) :
    HasRainbowCopy c (pair a b) := by
  have hm := hc.2.2.2.1
  by_cases h : m = 5
  · subst m;exact fiveBase hc
  apply False.elim
  apply oddObstruction hc ho
  by_cases he : m = 7 ∨ m = 9
  · exact oddSevenNine hc he
  have hl : 11 ≤ m := by omega
  obtain ⟨R,hr⟩ := getRep c
  obtain ⟨P,hp,ha⟩ := criticalRim hc hr (largeOddTwoConnected hc ho hl hr) (Or.inl ⟨ho,hl⟩)
  exact ⟨R,P,hr,hp,ha⟩

theorem evenBase (hc : critical c a b m) (he : m%2 = 0) :
    HasRainbowCopy c (pair a b) := by
  have hm := hc.2.2.2.1
  by_cases h : m = 6
  · subst m;exact sixBase hc
  exact False.elim (evenExchange hc he (by omega) (evenLargeRim hc he (by omega)))

theorem orderedBase (ha : 2 ≤ a) (hb : a ≤ b) (hs : a+b = m) (hm : 5 ≤ m) :
    antiRamsey (pairStart m) (pair a b) ≤ L m (pairStart m) := by
  apply (threshold _ _ _).mpr
  intro d hq
  apply Classical.byContradiction
  intro hf
  have hc : critical d a b m := ⟨ha,hb,hs,hm,rfl,hq,hf⟩
  by_cases he : m%2 = 0
  · exact hf (evenBase hc he)
  exact hf (oddBase hc (by omega))

theorem pairBase (ha : 2 ≤ a) (hb : 2 ≤ b) (hs : a+b = m) (hm : 5 ≤ m) :
    antiRamsey (pairStart m) (pair a b) ≤ L m (pairStart m) := by
  by_cases h : a ≤ b
  · exact orderedBase ha h hs hm
  apply Nat.le_trans _ (orderedBase hb (by omega : b ≤ a) (by omega) hm)
  exact monotoneAR (permContain (List.Perm.swap _ _ [])) (by
    have := (baseGap (m := m) (by omega)).1
    simp [pair];omega)

-- §1.3 and §3 lines 1036–1067.
theorem cheapDeletion (ha : 2 ≤ a) (hb : 2 ≤ b) (hs : a+b = m) (hn : 2*m ≤ n)
    (hf : avoids c (pair a b)) : ∃ v, lose c v ≤ m-2 := by
  apply Classical.byContradiction
  intro h
  apply hf
  apply splitLongPath ha hb hs hn
  intro G hr
  apply minLower (by omega)
  intro v
  have := deletionLoss hr v
  have h' : ¬ lose c v ≤ m-2 := fun hv => h ⟨v,hv⟩
  omega

theorem pairStep (ha : 2 ≤ a) (hb : 2 ≤ b) (hs : a+b = m) (hm : 5 ≤ m)
    (hn : pairStart m < n) (ih : antiRamsey (n-1) (pair a b) ≤ L m (n-1)) :
    antiRamsey n (pair a b) ≤ L m n := by
  have h := (baseGap (m := m) (by omega)).1
  apply arBound.mpr
  intro c hf
  obtain ⟨v,hv⟩ := cheapDeletion ha hb hs (by omega) hf
  have := deletionBound hf v
  have := linearStep (m := m) (n := n) (by omega) (by omega)
  omega

theorem twoPaths (ha : 2 ≤ a) (hb : 2 ≤ b) (hs : a+b = m) (hn : 2*m ≤ n) :
    antiRamsey n (pair a b) = max (C m) (L m n) := by
  by_cases h : m = 4
  · subst m
    have : a = 2 := by omega
    have : b = 2 := by omega
    subst a b
    exact fangTwoFours hn
  have hm : 5 ≤ m := by omega
  by_cases ht : n < pairStart m
  · rw [pairClique ha hb hs hn ht]
    have := crossover (by omega) hn
    omega
  apply Nat.le_antisymm _ (pairLower ha hb hs hn)
  apply Nat.le_trans _ (Nat.le_max_right _ _)
  clear hn
  induction n with
  | zero => unfold pairStart at ht;omega
  | succ k ih =>
    by_cases he : k+1 = pairStart m
    · rw [he];exact pairBase ha hb hs hm
    exact pairStep ha hb hs hm (by omega) (ih (by omega))

end
end EvenForest
