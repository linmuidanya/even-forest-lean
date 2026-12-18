import EvenForest.LongPath

namespace EvenForest
open Classical
noncomputable section
variable {n m : Nat}

variable {G : Graph n} {P Q : WalkList n} {c : Coloring n} {B : VSet n}
    {e : Edge n} {x y z : Fin n}

theorem divideMiddle (hl : P.length = 2*m-1) (hm : 3 ≤ m) :
    ∃ U V z, P = U ++ z::V ∧ U.length = m-1 ∧ V.length = m-1 := by
  have h := List.take_append_drop (m-1) P
  have h1 : (P.take (m-1)).length = m-1 := by rw [List.length_take];omega
  have h2 : (P.drop (m-1)).length = m := by rw [List.length_drop];omega
  obtain ⟨z,V,he⟩ := List.exists_cons_of_ne_nil (l := P.drop (m-1))
    (by intro h;rw [h] at h2;simp at h2;omega)
  rw [he] at h h2
  rw [List.length_cons] at h2
  exact ⟨_,V,z,h.symm,h1,by omega⟩

theorem middleHalf {U V : WalkList n} (hr : rep c G) (e : Edge n)
    (hp : pathOn G B (U ++ z::V)) (hu : U.length = m-1) (hv : V.length = m-1)
    (hm : 3 ≤ m) :
    ∃ T, pathOn (swapIn c G e) B T ∧ T.length = m ∧ T.getLast? = some z := by
  have h1 : pathOn G B (U ++ [z]) := by
    rw [show U ++ z::V = (U ++ [z]) ++ V by simp] at hp
    exact ⟨by simp,(List.nodup_append.mp hp.2.1).1,
      fun _ h => hp.2.2.1 _ (List.mem_append.mpr (Or.inl h)),
      (linkSplit (G := G) (P := U ++ [z]) hp.2.2.2).1⟩
  have h2 : pathOn G B (z::V) := ⟨by simp,(List.nodup_append.mp hp.2.1).2.1,
    fun _ h => hp.2.2.1 _ (List.mem_append.mpr (Or.inr h)),
    (linkSplit (G := G) (P := U) hp.2.2.2).2⟩
  by_cases h : ∃ f ∈ pathEdges (U ++ [z]), c f = c e
  · obtain ⟨f,hf,he⟩ := h
    have ht : linked (swapIn c G e) (z::V) := by
      intro g hg
      refine Or.inr ⟨h2.2.2.2 g hg,?_⟩
      intro he'
      have eq := repInject hr.1 (h1.2.2.2 _ hf) (h2.2.2.2 _ hg) (he.trans he'.symm)
      subst g
      have only (v : Fin n) (hi : incident f v) : v = z := by
        have ha := pathEnds hf v hi
        have hb := pathEnds hg v hi
        rcases List.mem_append.mp ha with hv|hv
        · exact False.elim ((List.nodup_append.mp hp.2.1).2.2 _ hv _ hb rfl)
        exact List.mem_singleton.mp hv
      have := only _ (Or.inl rfl)
      have := only _ (Or.inr rfl)
      have := f.property
      omega
    exact ⟨(z::V).reverse,⟨by simp,(List.reverse_perm _).symm.nodup h2.2.1,fun v h =>
      h2.2.2.1 _ (List.mem_reverse.mp h),linkReverse ht h2.2.1⟩,
      by simp only [List.length_reverse,List.length_cons];omega,by simp⟩
  exact ⟨U ++ [z],⟨h1.1,h1.2.1,h1.2.2.1,fun f hf =>
    Or.inr ⟨h1.2.2.2 _ hf,fun h' => h ⟨f,hf,h'⟩⟩⟩,by simp;omega,by simp⟩

theorem outsidePreserved (hg : largestRepComponent c G B) (hz : B z) (hx : ¬ B x)
    (he : e ∈ edgeBetween z x) : ∀ f, G f → ¬ B f.val.1 → c f ≠ c e := by
  intro f hf ho he'
  obtain ⟨S,hs,hz'⟩ := componentAt (swapIn c G e) (S := allV n) (x := z) trivial
  have hi : inside B S := by
    apply propagate hg.2.1.2.1 hz hz'
    rintro i j hi hb _ ⟨g,hg',hG⟩
    apply hs.2.2 _ _ hi trivial
    refine ⟨g,hg',Or.inr ⟨hG,?_⟩⟩
    intro eq
    have heq := repInject hg.1.1 hG hf (eq.trans he'.symm)
    subst g
    rcases pairVertices hg' with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ho hb
    exact ho (hg.2.1.2.2 _ _ hb trivial (adjSym (edgeAdj hf)))
  have hx' := hs.2.2 z x hz' trivial ⟨e,he,Or.inl rfl⟩
  exact Nat.not_le_of_gt (cardStrict hi hx' hx) (hg.2.2 _ _ (exchange hg.1 e) hs)

theorem longestOutside (hq : longest G (outside B) Q) (hc : component G (allV n) B)
    (hd : m-1 ≤ minDeg G) (hx : Q.head? = some x) : m ≤ Q.length := by
  have hs : inside (neighbors G x) (verts Q) := by
    intro y hy
    have hn : outside B y := fun hb => hq.1.2.2.1 _ (List.mem_of_head? hx)
      (hc.2.2 _ _ hb trivial (adjSym hy))
    apply Classical.byContradiction
    intro h
    have := hq.2 _ (pathPrepend hq.1 hx (adjSym hy) hn h)
    simp at this;omega
  have hh := cardStrict hs (List.mem_of_head? hx) (fun h => adjNe h rfl)
  rw [cardList hq.1.2.1] at hh
  have hmin : m-1 ≤ card (neighbors G x) := Nat.le_trans hd (minAt G x)
  omega

theorem joinOutside (hm : 3 ≤ m) (hg : largestRepComponent c G B)
    (hd : m-1 ≤ minDeg G) (hp : hasPath G B (2*m-1)) (hy : ¬ B y) :
    HasRainbowCopy c [2*m] := by
  obtain ⟨Q,hq⟩ := getLongest G (S := outside B) hy
  obtain ⟨x,hx⟩ : ∃ x, Q.head? = some x := ⟨_,List.head?_eq_some_head hq.1.1⟩
  have hxx := hq.1.2.2.1 _ (List.mem_of_head? hx)
  have hl := longestOutside hq hg.2.1 hd hx
  obtain ⟨P,hp',he⟩ := hp
  obtain ⟨U,V,z,rfl,hu,hv⟩ := divideMiddle he hm
  have hz : B z := hp'.2.2.1 z (by simp [verts])
  obtain ⟨e,he'⟩ := pairExists (x := z) (y := x) (fun eq => hxx (eq ▸ hz))
  have hem : e ∈ edgeBetween z x := by simp [he']
  obtain ⟨T,ht,htl,hh⟩ := middleHalf hg.1 e hp' hu hv hm
  have hr : linked (swapIn c G e) Q := by
    intro f hf
    have h1 := hq.1.2.2.2 _ hf
    have h2 := hq.1.2.2.1 _ (pathEnds hf _ (Or.inl rfl))
    exact Or.inr ⟨h1,outsidePreserved hg hz hxx hem f h1 h2⟩
  have h : pathOn (swapIn c G e) (allV n) (T ++ Q) := by
    refine ⟨by simp [ht.1],List.nodup_append.mpr ⟨ht.2.1,hq.1.2.1,?_⟩,
      fun _ _ => trivial,linkJoin ht.2.2.2 hr hh hx ⟨e,hem,Or.inl rfl⟩⟩
    rintro i hi j hj rfl
    exact hq.1.2.2.1 _ hj (ht.2.2.1 _ hi)
  exact repCopy (exchange hg.1 e) (copyPath (pathLengthDown h (by omega)
    (by rw [List.length_append];omega)))


end
end EvenForest
