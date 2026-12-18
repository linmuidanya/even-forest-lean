import EvenForest.Positions

namespace EvenForest

open Classical
noncomputable section
variable {n m : Nat}

/- §3.2. The maximizing representative and the outside-path alternatives.
   Some of these statements also serve §4.2 and Appendix A. -/
variable {a b : Nat} {c : Coloring n} {G : Graph n} {B : VSet n} {P Q : WalkList n}

def largestRepComponent (c : Coloring n) (G : Graph n) (B : VSet n) :=
  rep c G ∧ component G (allV n) B ∧
    ∀ R S, rep c R → component R (allV n) S → card S ≤ card B

theorem maximizeComponent (hn : 0 < n) (c : Coloring n) :
    ∃ G B, largestRepComponent c G B := by
  obtain ⟨G,hg⟩ := getRep c
  obtain ⟨B,hb,_⟩ := componentAt G (S := allV n) (x := ⟨0,hn⟩) trivial
  obtain ⟨a,⟨R,S,hr,hs,rfl⟩,hm⟩ := attain
    (fun k => ∃ R S, rep c R ∧ component R (allV n) S ∧ card S = k)
    n ⟨_,G,B,hg,hb,rfl⟩ (by rintro _ ⟨_,T,_,_,rfl⟩;exact cardLe T)
  exact ⟨R,S,hr,hs,fun H T hh ht => hm _ ⟨H,T,hh,ht,rfl⟩⟩

theorem noSmallBridge (hm : 3 ≤ m) (hd : m-1 ≤ minDeg G)
    (hs : ∀ S, component G (allV n) S → card S ≤ 2*m-2) :
    ∀ e, ¬ bridge G e := by
  rintro f ⟨hg,hne⟩
  let H : Graph n := fun e => G e ∧ e ≠ f
  obtain ⟨B,hb,hx⟩ := componentAt G (S := allV n) (x := f.val.1) trivial
  obtain ⟨X,hX,h1⟩ := componentAt H (S := allV n) (x := f.val.1) trivial
  obtain ⟨Y,hY,h2⟩ := componentAt H (S := allV n) (x := f.val.2) trivial
  have side : ∀ S, component H (allV n) S → ∀ v, S v → B v → inside S B := by
    intro S hc v hv h
    apply propagate hc.2.1 hv h
    rintro i j hi _ _ ⟨e,he,heg,_⟩
    exact hb.2.2 i j hi trivial ⟨e,he,heg⟩
  have ha : apart X Y := by
    intro v hv hv'
    have hh := propagate hY.2.1 hv' hv (fun i j hi _ _ => hX.2.2 i j hi trivial)
    obtain ⟨p,h,l,r⟩ := hX.2.1.2 _ _ h1 (hh _ h2)
    exact hne ⟨p,pathWiden h hX.1,l,r⟩
  have h := disjointCard ha (side X hX _ h1 hx)
    (side Y hY _ h2 (hb.2.2 _ _ hx trivial (edgeAdj hg)))
  have := bridgeSide hm hd (Or.inl rfl) hX h1
  have := bridgeSide hm hd (Or.inr rfl) hY h2
  have := hs B hb
  omega

theorem largeComponent (hm : 3 ≤ m) (hn : 2*m ≤ n) (hd : everyMin c (m-1))
    (hmax : largestRepComponent c G B) : 2*m-1 ≤ card B := by
  apply Classical.byContradiction
  intro h
  obtain ⟨hr,hb,hmax⟩ := hmax
  have hn' := noSmallBridge hm (hd _ hr) (fun S hs => by have := hmax _ S hr hs;omega)
  obtain ⟨x,hx⟩ := hb.2.1.1
  obtain ⟨y,hy⟩ := cardPos (S := outside B) (by have := cardOutside B;omega)
  obtain ⟨e,he⟩ := pairExists (x := x) (y := y) (fun eq => hy (eq ▸ hx))
  obtain ⟨S,hs,hi⟩ := componentAt (swapIn c G e) (S := allV n) (x := x) trivial
  have hsub := propagate hb.2.1 hx hi (fun _ _ hu _ _ => closedSwap hr hs hn' hu)
  have hj := hs.2.2 x y hi trivial ⟨e,by simp [he],Or.inl rfl⟩
  exact Nat.not_le_of_gt (cardStrict hsub hj hy) (hmax _ _ (exchange hr e) hs)

theorem longestInComponent (hm : 3 ≤ m) (hd : m-1 ≤ minDeg G)
    (hc : component G (allV n) B) (hs : 2*m-1 ≤ card B) :
    hasPath G B (2*m-1) := by
  obtain ⟨z,hz⟩ := hc.2.1.1
  obtain ⟨P,hp⟩ := getLongest G hz
  apply pathLengthDown hp.1 (by omega)
  apply Classical.byContradiction
  intro h
  have hl := List.head?_eq_some_head hp.1.1
  have hr := List.getLast?_eq_some_getLast hp.1.1
  have hh := minAt G (P.head hp.1.1)
  have hh' := minAt G (P.getLast hp.1.1)
  obtain ⟨Q,i,j,hq,he,h1,h2,ha⟩ := closeLongest hc hp hl hr (by omega)
  have := longestSpans hc.2.1 hq h1 h2 ha
  have := he.length_eq
  omega

-- Lemma 3.4, lem-min-deg-force-long-path
theorem forceLongPath (hm : 3 ≤ m) (hn : 2*m ≤ n) (hd : everyMin c (m-1)) :
    ∃ R, rep c R ∧ hasPath R (allV n) (2*m-1) := by
  obtain ⟨R,S,h⟩ := maximizeComponent (by omega) c
  obtain ⟨p,hp,hl⟩ := longestInComponent hm (hd _ h.1) h.2.1 (largeComponent hm hn hd h)
  exact ⟨R,h.1,p,pathWiden hp h.2.1.1,hl⟩

def longIn (G : Graph n) (P : WalkList n) (m : Nat) :=
  pathOn G (allV n) P ∧ P.length = 2*m-1
def pairOutside (c : Coloring n) (G : Graph n) (P Q : WalkList n) (a b : Nat) :=
  2 ≤ a ∧ a ≤ b ∧ 2*(a+b) ≤ n ∧ rep c G ∧ a+b-1 ≤ minDeg G ∧
    avoids c (pair a b) ∧ longIn G P (a+b) ∧ longest G (outside (verts P)) Q

-- Lines 1427–1446. The even positions are alternate P 1.
theorem outsidePositions (hs : pairOutside c G P Q a b) :
    1 ≤ Q.length ∧ Q.length < 2*a ∧ ∀ x, endpoint Q x →
      deg G x = a+b-1 ∧ neighbors G x = unionV (without (verts Q) x) (alternate P Q.length) := by sorry

theorem singletonComplete (hs : pairOutside c G P Q a b) (hr : Q.length = 1) :
    independent G (outside (verts P)) ∧
      ∀ x y, alternate P 1 x → ¬ alternate P 1 y → adj G x y := by sorry

theorem completeCrossPath (hm : 4 ≤ m) (hn : 2*m ≤ n) (hg : rep c G)
    (hs : card B = m-1) (hc : ∀ x y, B x → ¬ B y → adj G x y) :
    HasRainbowCopy c [2*m] := by sorry

-- Lines 1448–1460. Shared center and three disjoint wings.
def threeCliques (G : Graph n) (m : Nat) :=
  ∃ (x : Fin n) (A B C' : VSet n), apart A B ∧ apart A C' ∧ apart B C' ∧
    ∀ T ∈ [A,B,C'], ¬ T x ∧ card T = m-1 ∧ clique G (fun y => T y ∨ y = x)

theorem insertOutside (hs : pairOutside c G P Q a b) (hr : 2 ≤ Q.length)
    (hg : 2 ≤ a+b-Q.length) : hasPath G (allV n) (2*(a+b)) := by sorry

theorem balancedWings (hs : pairOutside c G P Q a b) (hr : 2 ≤ Q.length)
    (hg : a+b-Q.length < 2) :
    Q.length = a+b-1 ∧ a = b ∧ threeCliques G (a+b) := by sorry

theorem wingsPair (hm : 4 ≤ m) (hr : rep c G) (hw : threeCliques G m) :
    HasRainbowCopy c [m,m] := by sorry

theorem orderedSplit (ha : 2 ≤ a) (hb : a ≤ b) (hn : 2*(a+b) ≤ n)
    (hd : everyMin c (a+b-1)) : HasRainbowCopy c (pair a b) := by
  apply Classical.byContradiction
  intro hf
  obtain ⟨G,hr,P,hp,hl⟩ := forceLongPath (by omega) hn hd
  have hcard := cardOutside (verts P)
  rw [cardList hp.2.1] at hcard
  obtain ⟨x,hx⟩ := cardPos (S := outside (verts P)) (by omega)
  obtain ⟨Q,hq⟩ := getLongest G hx
  have ht : pairOutside c G P Q a b := ⟨ha,hb,hn,hr,hd _ hr,hf,⟨hp,hl⟩,hq⟩
  have hsub : contained (pair a b) [2*(a+b)] :=
    (sandwich (F := pair a b) (by simp [pair,allEven];omega) (m := a+b)
      (by simp [pair];omega)).2
  by_cases hs : Q.length = 1
  · exact hf (rainbowContain hsub (completeCrossPath (by omega) hn hr
      (alternateCard hp.2.1 hl) (singletonComplete ht hs).2))
  have hq' := (outsidePositions ht).1
  have ht' : 2 ≤ Q.length := by omega
  by_cases hg : 2 ≤ a+b-Q.length
  · exact hf (rainbowContain hsub (repCopy hr (copyPath (insertOutside ht ht' hg))))
  obtain ⟨_,he,hw⟩ := balancedWings ht ht' (by omega)
  have h := wingsPair (by omega) hr hw
  rw [show pair a b = [a+b,a+b] by unfold pair;congr 1 <;> grind] at hf
  exact hf h

-- Lemma 3.5, lem-long-path-splitting
theorem splitLongPath (ha : 2 ≤ a) (hb : 2 ≤ b) (hs : a+b = m) (hn : 2*m ≤ n)
    (hd : everyMin c (m-1)) : HasRainbowCopy c (pair a b) := by
  subst m
  by_cases h : a ≤ b
  · exact orderedSplit ha h hn hd
  rw [Nat.add_comm] at hn hd
  exact rainbowContain (permContain (List.Perm.swap _ _ [])) (orderedSplit hb (by omega) hn hd)

/- §4.2. The reserved edge is a host edge. -/
theorem reservePositions (hm : 3 ≤ m) (hn : 2*m < n) (hr : rep c G)
    (hd : m-1 ≤ minDeg G) (hp : longIn G P m) (hf : avoids c (D m)) :
    independent G (outside (verts P)) ∧
    ∀ x, x ∉ P → neighbors G x = alternate P 1 := by
  have _ := hn
  have hlong : ¬ hasPath G (allV n) (2*m) := by
    intro h
    apply hf
    apply rainbowContain (F := [2*m]) _ (repCopy hr (copyPath h))
    exact (sandwich (by simp [allEven,D];omega) (m := m) (by simp [D];omega)).2
  have hi : independent G (outside (verts P)) := by
    intro e he hg
    have hn1 : e.val.1 ∉ P := he.1
    have hn2 : e.val.2 ∉ P := he.2
    have hne := adjNe (edgeAdj hg)
    have hlen := hp.2
    obtain ⟨v,t,rfl⟩ := List.exists_cons_of_ne_nil hp.1.1
    have ht : linked G t := (linkSplit (G := G) (P := [v]) hp.1.2.2.2).2
    have htd := (List.nodup_cons.mp hp.1.2.1).2
    have hE : pathEdges [e.val.1,e.val.2] = [e] := by simp [pathEdges,edgeBetween,e.property]
    apply hf
    apply repCopy hr
    refine ⟨[t,[e.val.1,e.val.2]],⟨?_,?_⟩,?_⟩
    · simp only [List.length_cons] at hlen
      simp [D];omega
    · simp [List.nodup_append,List.nodup_cons,htd,hne]
      grind
    intro f h
    simp only [onEdges,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.mem_append,
      hE,List.mem_singleton] at h
    exact h.elim (ht f) (fun eq => eq ▸ hg)
  refine ⟨hi,?_⟩
  intro x hx
  apply forcedAlternate hm hp.1 hp.2 (Nat.le_trans hd (minAt G x)) hx _ hlong
  rintro y ⟨e,he,hg⟩
  apply Classical.byContradiction
  intro hy
  apply hi e _ hg
  have := pairVertices he
  change y ∉ P at hy
  unfold endsIn outside verts
  grind

theorem replaceOddEndpoint (hm : 3 ≤ m) (hr : rep c G) (hp : longIn G P m)
    {x y v : Fin n} (hv : P.head? = some v) (hx : x ∉ P) (hy : y ∉ P) (hne : x ≠ y)
    (ha : ∀ z, alternate P 1 z → adj G x z) :
    ∃ Q, pathOn G (allV n) Q ∧ Q.length = 2*m-2 ∧ v ∉ Q ∧ y ∉ Q ∧
      ∀ i, hostColor c v y i → i ∉ colors c (pathGraph Q) := by
  obtain ⟨t,rfl⟩ := List.head?_eq_some_iff.mp hv
  have hl := hp.2
  have hl' : t.length = 2*m-2 := by simp only [List.length_cons] at hl;omega
  have hne' : v ≠ y := fun h => hy (by simp [h])
  obtain ⟨e,he⟩ := pairExists hne'
  obtain ⟨f,hg,hc⟩ := hr.2 e
  have hv' := (List.nodup_cons.mp hp.1.2.1).1
  have hy' : y ∉ t := fun h => hy (List.mem_cons_of_mem _ h)
  have hvx : v ≠ x := fun eq => hx (by simp [eq])
  suffices ∃ Q, pathOn G (allV n) Q ∧ Q.length = 2*m-2 ∧ v ∉ Q ∧ y ∉ Q ∧
      f ∉ pathEdges Q by
    obtain ⟨Q,hq,hql,hv,hy,hf⟩ := this
    refine ⟨Q,hq,hql,hv,hy,?_⟩
    rintro i ⟨g,hg',rfl⟩ hi
    have : g = e := by simpa [he] using hg'
    subst g
    obtain ⟨a,hh,he'⟩ := (memColors _).mp hi
    have eq := repInject hr.1 (hq.2.2.2 a hh) hg (he'.trans hc.symm)
    exact hf (eq ▸ hh)
  by_cases hf : f ∈ pathEdges t
  · obtain ⟨i,a,b,h1,h2,hf'⟩ := edgeIndex hf
    have hodd : ∃ j z, t[j]? = some z ∧ j%2 = 1 ∧ incident f z := by
      by_cases h : i%2 = 1
      · exact ⟨i,a,h1,h,(pairEnds hf').1⟩
      exact ⟨i+1,b,h2,by omega,(pairEnds hf').2.1⟩
    obtain ⟨j,z,hz,hj,hiz⟩ := hodd
    let r := fun w => if w = z then x else w
    have hmap : pathOn G (allV n) ((v::t).map r) :=
      replacePosition hp.1 hl hx (i := j+1) hz (by omega) ha
    have hq : linked G (t.map r) := (linkSplit (G := G) (P := [r v]) hmap.2.2.2).2
    refine ⟨t.map r,⟨by intro h;have := congrArg List.length h;rw [List.length_map,List.length_nil] at this;omega,
      (List.nodup_cons.mp hmap.2.1).2,fun _ _ => trivial,hq⟩,by simp [hl'],?_,?_,?_⟩
    · intro h
      obtain ⟨w,hw,heq⟩ := List.mem_map.mp h
      unfold r at heq;grind
    · intro h
      obtain ⟨w,hw,heq⟩ := List.mem_map.mp h
      unfold r at heq;grind
    intro h
    obtain ⟨w,hw,heq⟩ := List.mem_map.mp (pathEnds h z hiz)
    have := List.mem_iff_getElem?.mpr ⟨j,hz⟩
    unfold r at heq;grind
  exact ⟨t,⟨by intro h;simp [h] at hl';omega,(List.nodup_cons.mp hp.1.2.1).2,
    fun _ _ => trivial,(linkSplit (G := G) (P := [v]) hp.1.2.2.2).2⟩,hl',hv',hy',hf⟩

-- Lemma 4.2, lines 1963–1972, strict inequality in the host order.
theorem forceD (hm : 3 ≤ m) (hn : 2*m < n) (hd : everyMin c (m-1)) :
    HasRainbowCopy c (D m) := by
  apply Classical.byContradiction
  intro hf
  obtain ⟨G,hr,P,hp,hl⟩ := forceLongPath hm (by omega) hd
  have hlong : longIn G P m := ⟨hp,hl⟩
  obtain ⟨f,hf'⟩ := outsidePair (S := verts P) (by rw [cardList hp.2.1];omega)
  obtain ⟨v,hh⟩ : ∃ v, P.head? = some v := by
    cases P with
    | nil => simp at hl;omega
    | cons v t => exact ⟨_,rfl⟩
  have hne : f.val.1 ≠ f.val.2 := by have := f.property;omega
  have hx := (reservePositions hm hn hr (hd G hr) hlong hf).2 f.val.1 hf'.1
  obtain ⟨Q,hq,hql,hv,hy,hc⟩ := replaceOddEndpoint hm hr hlong hh hf'.1 hf'.2 hne
    (fun z hz => show neighbors G _ z from hx.symm ▸ hz)
  have hne' : v ≠ f.val.2 := fun h => hf'.2 (h ▸ List.mem_of_head? hh)
  obtain ⟨e,he⟩ := pairExists hne'
  have he' := hc (c e) ⟨e,by simp [he],rfl⟩
  apply hf
  apply repCopy (exchange hr e)
  refine ⟨[Q,[v,f.val.2]],⟨by simp [D,hql],?_⟩,?_⟩
  · simp [List.nodup_append,List.nodup_cons,hq.2.1,hne']
    grind
  intro g hg
  simp only [onEdges,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.mem_append] at hg
  rcases hg with hg|hg
  · exact Or.inr ⟨hq.2.2.2 g hg,fun h => he' ((memColors _).mpr ⟨g,hg,h⟩)⟩
  exact Or.inl (by simpa [pathEdges,he] using hg)

/-- §4.2. Once the host is nonspanning, the one-step bound applies to every
    even forest containing an isolated edge. No matching formula is needed. -/
theorem isolatedStepBound {F : List Nat} (hf : allEven F) (hs : F.sum = 2*m)
    (h2 : 2 ∈ F) (hm : 3 ≤ m) (hn : 2*m < n) :
    antiRamsey n F ≤ antiRamsey (n-1) F + (m-2) := by
  apply arBound.mpr
  intro d ha
  apply Classical.byContradiction
  intro h
  apply ha
  apply rainbowContain (reserveEdge hf hs (by omega) h2)
  apply forceD hm hn
  intro R hr
  have := deletionMin ha R hr
  omega

/-- §4, lines 1547–1567. The excess over the linear construction cannot
    increase with host order, even from a spanning starting host. -/
theorem isolatedPropagation {F : List Nat} (hf : allEven F) (hs : F.sum = 2*m)
    (h2 : 2 ∈ F) (hm : 3 ≤ m) {j : Nat} (hj : 2*m ≤ j) (hn : j ≤ n) :
    antiRamsey n F + L m j ≤ antiRamsey j F + L m n := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases he : j = k+1
    · subst j;exact Nat.le_refl _
    have ht : 2*m < k+1 := by omega
    have hu := isolatedStepBound hf hs h2 hm ht
    have hl := linearStep hm ht
    simp only [Nat.add_sub_cancel] at hu hl
    have := ih (by omega)
    omega


end
end EvenForest
