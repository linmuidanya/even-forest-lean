import EvenForest.Equality
import EvenForest.Joining

namespace EvenForest

open Classical
noncomputable section
variable {n m : Nat}

/- Appendix A, lines 2179–2204. The path assembled here is a single P₂ₘ. -/
variable {c : Coloring n} {G : Graph n} {P Q : WalkList n} {B : VSet n}

theorem inductionConnected (ht : pathTrial c m) (hn : pathStart m < n)
    (hd : everyMin c (m-1)) (hg : largestRepComponent c G B) :
    connected G (allV n) ∧ hasPath G (allV n) (2*m-1) := by
  have _ := hn
  have hl := largeComponent ht.1 ht.2.1 hd hg
  have hp := longestInComponent ht.1 (hd _ hg.1) hg.2.1 hl
  have he : B = allV n := by
    apply funext
    intro y
    apply propext
    refine ⟨hg.2.1.1 _,fun _ => ?_⟩
    exact Classical.byContradiction fun hy => ht.2.2.2 (joinOutside ht.1 hg (hd _ hg.1) hp hy)
  exact he ▸ (show connected G B ∧ hasPath G B (2*m-1) from ⟨hg.2.1.2.1,hp⟩)

def longestFrom (G : Graph n) (B : VSet n) (x : Fin n) (Q : WalkList n) :=
  pathOn G B Q ∧ Q.head? = some x ∧
    ∀ R, pathOn G B R → R.head? = some x → R.length ≤ Q.length

structure AttachedPath (G : Graph n) (m : Nat) (P Q : WalkList n) (B : VSet n) : Prop where
  order : 3 ≤ m
  host : 2*m < n
  conn : connected G (allV n)
  deg : m-1 ≤ minDeg G
  long : longIn G P m
  noPath : ¬ hasPath G (allV n) (2*m)
  comp : component G (outside (verts P)) B
  start : ∃ x, longestFrom G B x Q ∧ ∃ y ∈ P, adj G x y

theorem prescribedPositions (hp : AttachedPath G m P Q B) :
    Q.length ≤ m-1 ∧ ∀ x, Q.getLast? = some x →
      ∀ v ∈ P, adj G x v ↔ alternate P Q.length v := by sorry

theorem rotateOutside (hp : AttachedPath G m P Q B) (hh : 2 ≤ Q.length) :
    Q.length = m-1 ∧ verts Q = B ∧
    ∃ v, atPos P m v ∧ clique G (fun x => B x ∨ x = v) := by sorry

theorem replaceHalves (hp : AttachedPath G m P Q B) (hh : 2 ≤ Q.length) :
    threeCliques G m := by sorry

theorem wingsPath (hm : 3 ≤ m) (hr : rep c G) (hw : threeCliques G m) :
    HasRainbowCopy c [2*m] := by sorry

theorem prependOutside (hm : 3 ≤ m) (hn : 2*m < n) (hr : rep c G) (hp : longIn G P m)
    (hs : ∀ x, x ∉ P → neighbors G x = alternate P 1) :
    HasRainbowCopy c [2*m] := by sorry

theorem pathFinish (hm : 3 ≤ m) (hn : 2*m < n) (hr : rep c G)
    (hg : connected G (allV n)) (hd : m-1 ≤ minDeg G) (hp : longIn G P m) :
    HasRainbowCopy c [2*m] := by
  by_cases h : hasPath G (allV n) (2*m)
  · exact repCopy hr (copyPath h)
  apply Classical.byContradiction
  intro hf
  apply hf
  apply prependOutside hm hn hr hp
  intro v hv
  obtain ⟨B,hb,hv'⟩ := componentAt G (S := outside (verts P)) (x := v) hv
  have he : ∃ x, B x ∧ ∃ y ∈ P, adj G x y := by
    apply Classical.byContradiction
    intro hne
    have hs : inside (allV n) B := by
      apply propagate hg (x := v) trivial hv'
      intro i j hi _ _ ha
      exact hb.2.2 _ _ hi (fun hj => hne ⟨i,hi,j,hj,ha⟩) ha
    have hl := hp.2
    obtain ⟨y,hy⟩ := List.exists_mem_of_length_pos (l := P) (by omega)
    exact hb.1 y (hs y trivial) hy
  obtain ⟨x,hx,hy⟩ := he
  obtain ⟨k,⟨Q,hq,hh,rfl⟩,hmax⟩ := attain
      (fun k => ∃ Q, pathOn G B Q ∧ Q.head? = some x ∧ Q.length = k) n
      ⟨_,[x],pathSingleton G hx,rfl,rfl⟩ (by
        rintro _ ⟨q,hq,_,rfl⟩;rw [← cardList hq.2.1];exact cardLe _)
  have ht : AttachedPath G m P Q B :=
    ⟨hm,hn,hg,hd,hp,h,hb,x,⟨hq,hh,fun r hr he => hmax _ ⟨r,hr,he,rfl⟩⟩,hy⟩
  by_cases hl : 2 ≤ Q.length
  · exact False.elim (hf (wingsPath hm hr (replaceHalves ht hl)))
  obtain ⟨t,rfl⟩ := List.head?_eq_some_iff.mp hh
  have he' : t = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hl;omega)
  subst t
  have hno (y : Fin n) (hy : B y) (ha : adj G x y) : False := by
    have hne := adjNe ha
    have := hmax 2 ⟨_,pathPrepend (pathSingleton G hy) rfl ha hx (by simp [hne]),rfl,rfl⟩
    simp at this
  have hall := propagate hb.2.1 hx (T := fun i => i = x) rfl
    (by rintro i j rfl _ hj ha;exact False.elim (hno j hj ha))
  have heq : v = x := hall v hv'
  subst v
  apply funext
  intro z
  apply propext
  by_cases hz : z ∈ P
  · exact (prescribedPositions ht).2 x rfl z hz
  have h1 : ¬ adj G x z := fun ha => hno z (hb.2.2 _ _ hx hz ha) ha
  have h2 : ¬ alternate P 1 z := by
    rintro ⟨i,⟨_,hi⟩,_⟩
    obtain ⟨hi',rfl⟩ := List.getElem?_eq_some_iff.mp hi
    exact hz (List.getElem_mem hi')
  exact iff_of_false h1 h2

theorem pathThreshold (hm : 3 ≤ m) :
    2*m ≤ pathStart m ∧ (pathStart m ≤ n → C m ≤ L m n+1) := by
  by_cases he : m = 3
  · subst m
    have hl : L 3 n = n := by simp [L,chooseTwo]
    rw [hl]
    change 6 ≤ 6 ∧ (6 ≤ n → 7 ≤ n+1)
    omega
  have h4 : 4 ≤ m := by omega
  have h := (baseGap h4).1
  simp only [pathStart,he,↓reduceIte]
  refine ⟨by omega,fun hn => ?_⟩
  have := (crossover h4 (n := n) (by omega)).mpr hn
  omega

theorem pathBase (hm : 3 ≤ m) (hn : 2*m ≤ n) (hb : n ≤ pathStart m) :
    antiRamsey n [2*m] ≤ max (C m) (L m n+1) := by
  by_cases he : m = 3
  · subst m
    change n ≤ 6 at hb
    have : n = 6 := by omega
    subst n;exact pathSix
  apply (threshold _ _ _).mpr
  intro c hq
  apply Classical.byContradiction
  intro hf
  have ht : initialTrial c m :=
    ⟨⟨hm,hn,by unfold pathColors;omega,hf⟩,hb⟩
  obtain ⟨heq,hn',_⟩ := onlyEquality ht (by omega)
  obtain ⟨G,hr,hg⟩ := pathConnected ht
  have hd := equalityMin heq hr hg
  have hc : component G (allV n) (allV n) := ⟨fun _ h => h,hg,fun _ _ _ h _ => h⟩
  obtain ⟨P,hp,hl⟩ := longestInComponent hm hd hc (by rw [cardAll];omega)
  exact hf (pathFinish hm hn' hr hg hd ⟨hp,hl⟩)

theorem pathStep (hm : 3 ≤ m) (hn : pathStart m < n)
    (ih : antiRamsey (n-1) [2*m] ≤ L m (n-1)+1) :
    antiRamsey n [2*m] ≤ L m n+1 := by
  have h := pathThreshold (n := n) hm
  have h' := h.2 (by omega)
  have hn' : 2*m < n := by omega
  apply (threshold _ _ _).mpr
  intro c hq
  apply Classical.byContradiction
  intro hf
  have ht : pathTrial c m := ⟨hm,by omega,by unfold pathColors;omega,hf⟩
  have hd : everyMin c (m-1) := by
    intro G hr
    have := linearStep hm hn'
    have := deletionMin hf G hr
    omega
  obtain ⟨G,B,hg⟩ := maximizeComponent (by omega) c
  obtain ⟨hc,P,hp,hl⟩ := inductionConnected ht hn hd hg
  exact hf (pathFinish hm hn' hg.1 hc (hd _ hg.1) ⟨hp,hl⟩)

-- Theorem A.1, Yuan 1 (even specialization). This is also (1.2), second line.
theorem yuanEvenPath (hm : 3 ≤ m) (hn : 2*m ≤ n) :
    antiRamsey n [2*m] = max (C m) (L m n+1) := by
  apply Nat.le_antisymm _ (pathLower hm hn)
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases h : k+1 ≤ pathStart m
    · exact pathBase hm hn h
    have ht := pathThreshold (n := k) hm
    have := ht.2 (by omega)
    have ih' := ih (by omega)
    exact Nat.le_trans (pathStep hm (by omega) (by simp;omega)) (Nat.le_max_right _ _)

end
end EvenForest
