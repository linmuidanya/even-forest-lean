import EvenForest.LongPath

namespace EvenForest

open Classical
noncomputable section
variable {n m : Nat}

/- §4.1, lines 1585–1639. Ghalavand's directed argument is reproduced here.
   A digraph permits opposite arcs. Loops are explicitly excluded. -/
abbrev Digraph (m : Nat) := Fin m → Fin m → Prop
def loopless (A : Digraph m) := ∀ x, ¬ A x x
def arcs (A : Digraph m) (S : VSet m) :=
  ((List.finRange m).map fun i =>
    card (n := m) (fun j => S i ∧ S j ∧ A i j ∧ i ≠ j)).sum
def dipath (A : Digraph m) (p : WalkList m) :=
  p ≠ [] ∧ p.Nodup ∧ ∀ i x y, p[i]? = some x → p[i+1]? = some y → A x y
def dLongest (A : Digraph m) (p : WalkList m) :=
  dipath A p ∧ ∀ q, dipath A q → q.length ≤ p.length
def dHamiltonian (A : Digraph m) (S : VSet m) :=
  ∃ p, dipath A p ∧ verts p = S ∧ ∃ x y, p.head? = some x ∧ p.getLast? = some y ∧ A y x
def dCap (m : Nat) := (antiRamsey (2*m) (matching m) - m)/2

def labels (G : Graph (2*m)) (x y : Fin m → Fin (2*m)) :=
  (∀ i, adj G (x i) (y i)) ∧ ((List.finRange m).flatMap fun i => [x i,y i]).Nodup
def linkArcs (G : Graph (2*m)) (x y : Fin m → Fin (2*m)) : Digraph m :=
  fun i j => i ≠ j ∧ adj G (y i) (x j)

variable {A : Digraph m} {p : WalkList m} {G : Graph (2*m)} {c : Coloring (2*m)}

theorem orientMatching (hm : 3 ≤ m) (hg : copyIn G (matching m)) :
    ∃ x y, labels G x y ∧ size G ≤ m + 2*arcs (linkArcs G x y) (allV m) := by sorry

theorem arcThreshold (hm : 3 ≤ m) :
    dCap m = if m = 3 then 1 else if m = 4 then 5 else if m = 5 then 10 else (m-2)^2 := by
  unfold dCap
  rw [matchingSpanning hm,matchingBranches hm]
  by_cases h : m ≤ 6
  · have : m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 := by omega
    rcases this with rfl|rfl|rfl|rfl <;> decide
  simp only [h,show m ≠ 3 by omega,show m ≠ 4 by omega,show m ≠ 5 by omega,↓reduceIte]
  unfold K
  have he := twiceChoose (2*m-3)
  let t := m-2
  have h1 : 2*m-3 = 2*t+1 := by omega
  rw [h1] at he ⊢
  have h2 : chooseTwo (2*t+1) = 2*t*t+t := by grind
  rw [h2,show m-2 = t from rfl,Nat.pow_two,Nat.mul_assoc]
  have : m = t+2 := by omega
  omega

theorem shortArcProduct {s t a : Nat} (hm : 4 ≤ m) (h : s+t ≤ m)
    (ha : a + s + t ≤ s*t + m) : 4*a ≤ m^2 := by
  have hst : 4*(s*t) ≤ (s+t)*(s+t) := by
    by_cases hle : s ≤ t
    · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hle
      have : (s+(s+d))*(s+(s+d)) = 4*(s*(s+d)) + d*d := by grind
      omega
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge hle)
    have : (t+d+t)*(t+d+t) = 4*((t+d)*t) + d*d := by grind
    omega
  have hmul := Nat.mul_le_mul_right (m-(s+t)) (show 4 ≤ m+(s+t) by omega)
  have he : m*m = (s+t)*(s+t) + (m+(s+t))*(m-(s+t)) := by
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le h
    rw [hd,Nat.add_sub_cancel_left]
    grind
  rw [Nat.pow_two]
  omega

theorem shortDirected (hl : loopless A) (hp : dLongest A p) (hy : p.length ≤ 2)
    (hm : 3 ≤ m) (hr : p.length ≤ m-2) :
    (p.length = 1 → arcs A (allV m) = 0) ∧ 4*arcs A (allV m) ≤ m^2 := by
  have hne (i j : Fin m) (h : A i j) : i ≠ j := fun e => hl j (e ▸ h)
  have hzero (hs : p.length = 1) : arcs A (allV m) = 0 := by
    have hnone : ∀ i j, ¬ A i j := by
      intro i j h
      have hq : dipath A [i,j] := by
        refine ⟨by simp,by simp [hne i j h],?_⟩
        intro k u v ha hb
        cases k with
        | zero => simp at ha hb;subst u v;exact h
        | succ _ => simp at hb
      have ht := hp.2 _ hq
      simp [hs] at ht
    have hz (q : WalkList m) : (q.map (fun i =>
        card (n := m) (fun j => allV m i ∧ allV m j ∧ A i j ∧ i ≠ j))).sum = 0 := by
      induction q with
      | nil => rfl
      | cons i t ih =>
        rw [List.map_cons,List.sum_cons,ih,Nat.add_zero]
        simp [card,hnone]
    exact hz (List.finRange m)
  refine ⟨hzero,?_⟩
  by_cases h1 : p.length = 1
  · rw [hzero h1];simp
  have hpos := List.length_pos_iff.mpr hp.1.1
  have h4 : 4 ≤ m := by omega
  have hback : ∀ i j k, A i j → A j k → i = k := by
    intro i j k hij hjk
    apply Classical.byContradiction
    intro hik
    have hq : dipath A [i,j,k] := by
      refine ⟨by simp,by simp [hne i j hij,hne j k hjk,hik],?_⟩
      intro l u v ha hb
      match l with
      | 0 => simp at ha hb;subst u v;exact hij
      | 1 => simp at ha hb;subst u v;exact hjk
      | _+2 => simp at hb
    have ht := hp.2 _ hq
    simp only [List.length_cons,List.length_nil] at ht
    omega
  -- Sources, sinks, and vertices on opposite pairs. The latter send just one arc each.
  let T : VSet m := fun i => ∀ j, ¬ A i j
  let S : VSet m := fun i => ¬ T i ∧ ∀ j, ¬ A j i
  let N (i : Fin m) : VSet m := fun j => allV m i ∧ allV m j ∧ A i j ∧ i ≠ j
  have hst : apart S T := fun _ h => h.1
  have hbound (q : WalkList m) :
      (q.map (fun i => card (N i))).sum + hits S q + hits T q ≤
      hits S q * card T + q.length := by
    induction q with
    | nil => simp [hits]
    | cons i q ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons]
      have hcnt (B : VSet m) : hits B (i::q) = hits B q + (if B i then 1 else 0) := by
        by_cases h : B i <;> simp [hits,h]
      rw [hcnt,hcnt]
      by_cases ht : T i
      · have hs : ¬ S i := fun h => hst i h ht
        have he : card (N i) = 0 := by simp [card,N,show ∀ j, ¬ A i j from ht]
        simp only [hs,ht,↓reduceIte,he,Nat.add_zero];omega
      by_cases hs : S i
      · have he : card (N i) ≤ card T := by
          apply cardMono
          intro j hj k hk
          have eq := hback i j k hj.2.2.1 hk
          exact hs.2 j (eq ▸ hk)
        simp only [hs,ht,↓reduceIte,Nat.add_zero,Nat.succ_mul]
        omega
      have hh : ∃ j, A j i := by
        apply Classical.byContradiction
        intro h
        exact hs ⟨ht,fun j hj => h ⟨j,hj⟩⟩
      obtain ⟨j,hj⟩ := hh
      have he : card (N i) ≤ 1 :=
        lenSubset (distinctVertices (N i)) (r := [j]) fun k hk =>
          List.mem_singleton.mpr (hback j i k hj (vertexMem.mp hk).2.2.1).symm
      simp only [hs,ht,↓reduceIte,Nat.add_zero];omega
  have hc := disjointCard hst (B := allV m) (fun _ _ => trivial) (fun _ _ => trivial)
  rw [cardAll] at hc
  apply shortArcProduct h4 hc
  have hb := hbound (List.finRange m)
  rw [List.length_finRange] at hb
  exact hb

theorem directedCycleCase (hl : loopless A) (hp : dLongest A p) (hy : 3 ≤ p.length)
    (hr : p.length ≤ m-2) (hc : dHamiltonian A (verts p)) :
    arcs A (allV m) ≤ (m-2)^2 := by sorry

theorem directedOpenCase (hl : loopless A) (hp : dLongest A p) (hy : 3 ≤ p.length)
    (hr : p.length ≤ m-2) (hc : ¬ dHamiltonian A (verts p)) :
    arcs A (verts p) ≤ (p.length-1)^2 ∧
      arcs A (allV m) + (p.length-2)*(m-p.length-2) ≤ (m-2)^2+1 := by sorry

theorem missingArcStar (hl : loopless A) {S : VSet m} (hs : 4 ≤ card S)
    (hc : ¬ dHamiltonian A S) (he : arcs A S = (card S-1)^2) :
    ∃ v, S v ∧ ((∀ x y, S x → S y → x ≠ y → ¬ A x y → x = v) ∨
      (∀ x y, S x → S y → x ≠ y → ¬ A x y → y = v)) := by sorry

theorem directedEqualityCase (hl : loopless A) (hp : dLongest A p) (hy : 4 ≤ p.length)
    (hr : p.length+2 = m) (hc : ¬ dHamiltonian A (verts p)) :
    arcs A (allV m) ≤ (m-2)^2 := by sorry

theorem directedBound (hm : 3 ≤ m) (hl : loopless A)
    (hp : ¬ ∃ p, dipath A p ∧ p.length = m-1) : arcs A (allV m) ≤ dCap m := by
  let v : Fin m := ⟨0,by omega⟩
  have hs : dipath A [v] := by
    refine ⟨by simp,by simp,?_⟩
    intro i x y _ h
    have := (List.getElem?_eq_some_iff.mp h).choose
    simp at this
  obtain ⟨k,⟨p,hp',rfl⟩,hmax⟩ := attain (fun k => ∃ p, dipath A p ∧ p.length = k)
    m ⟨1,[v],hs,rfl⟩ (by rintro _ ⟨p,hp,rfl⟩;rw [← cardList hp.2.1];exact cardLe _)
  have h : dLongest A p := ⟨hp',fun q hq => hmax _ ⟨q,hq,rfl⟩⟩
  have hr : p.length ≤ m-2 := by
    apply Classical.byContradiction
    intro hn
    have he : (p.take (m-1)).length = m-1 := by rw [List.length_take];omega
    apply hp
    refine ⟨_,⟨by intro e;rw [e] at he;simp at he;omega,
      hp'.2.1.sublist (List.take_sublist _ _),?_⟩,he⟩
    intro i x y hx hy
    have hi := (List.getElem?_eq_some_iff.mp hy).choose
    rw [he] at hi
    rw [List.getElem?_take_of_lt (by omega)] at hx hy
    exact hp'.2.2 i x y hx hy
  rw [arcThreshold hm]
  have hh := h.2 _ hs
  change 1 ≤ p.length at hh
  by_cases ht : p.length ≤ 2
  · obtain ⟨h1,h2⟩ := shortDirected hl h ht hm hr
    by_cases h3 : m = 3
    · have := h1 (by omega);omega
    by_cases h4 : m = 4
    · subst m;simp at h2 ⊢;omega
    by_cases h5 : m = 5
    · subst m;simp at h2 ⊢;omega
    simp only [h3,h4,h5,↓reduceIte]
    have := Nat.mul_le_mul (show m ≤ 2*(m-2) by omega) (show m ≤ 2*(m-2) by omega)
    rw [Nat.pow_two] at h2 ⊢
    grind
  have hy : 3 ≤ p.length := by omega
  simp only [show m ≠ 3 by omega,show m ≠ 4 by omega,↓reduceIte]
  by_cases hc : dHamiltonian A (verts p)
  · have := directedCycleCase hl h hy hr hc
    split
    · subst m;simp at this;omega
    exact this
  have hu := (directedOpenCase hl h hy hr hc).2
  split
  · subst m;simp at hu;omega
  by_cases he : p.length+2 = m
  · exact directedEqualityCase hl h (by omega) he hc
  have := Nat.mul_pos (show 0 < p.length-2 by omega) (show 0 < m-p.length-2 by omega)
  omega

theorem directedLift (hm : 3 ≤ m) (hr : rep c G) {x y : Fin m → Fin (2*m)}
    (hl : labels G x y) (hp : dipath (linkArcs G x y) p) (hs : p.length = m-1) :
    HasRainbowCopy c (D m) := by
  let f : Fin m → WalkList (2*m) := fun j => [x j,y j]
  have hpair (j : Fin m) : linked G (f j) := by
    intro e he
    exact edgeOfAdj (hl.1 j) e (by simpa [pathGraph,onEdges,f,pathEdges] using he)
  have hlink (q : WalkList m) (hq : dipath (linkArcs G x y) q) : linked G (q.flatMap f) := by
    induction q with
    | nil => exact False.elim (hq.1 rfl)
    | cons j t ih =>
      cases t with
      | nil => simpa using hpair j
      | cons k t =>
        have ht : dipath (linkArcs G x y) (k::t) :=
          ⟨by simp,(List.nodup_cons.mp hq.2.1).2,fun i u v hu hv => hq.2.2 (i+1) u v hu hv⟩
        rw [List.flatMap_cons]
        exact linkJoin (hpair j) (ih ht) rfl rfl (hq.2.2 0 j k rfl rfl).2
  have hlen (q : WalkList m) : (q.flatMap f).length = 2*q.length := by
    induction q with
    | nil => rfl
    | cons j t ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons]
      change 2 + _ = 2*(t.length+1)
      omega
  have hex : ∃ i : Fin m, i ∉ p := by
    apply Classical.byContradiction
    intro h
    have hle := lenSubset (List.nodup_finRange m) (r := p)
      (fun i _ => Classical.byContradiction fun hi => h ⟨i,hi⟩)
    rw [List.length_finRange] at hle
    omega
  obtain ⟨i,hi⟩ := hex
  have hd := List.nodup_cons.mpr ⟨hi,hp.2.1⟩
  have hperm : (List.finRange m).Perm (i::p) := by
    apply (List.perm_ext_iff_of_nodup (List.nodup_finRange m) hd).mpr
    intro j
    refine ⟨fun _ => ?_,fun _ => List.mem_finRange _⟩
    apply Classical.byContradiction
    intro hj
    have hle := lenSubset (List.nodup_cons.mpr ⟨hj,hd⟩) (r := List.finRange m)
      (fun _ _ => List.mem_finRange _)
    simp only [List.length_cons,List.length_finRange] at hle
    omega
  have hs' : ((i::p).flatMap f).Nodup := by
    rw [List.flatMap_def]
    exact (hperm.map f).flatten.nodup (by rw [← List.flatMap_def];exact hl.2)
  rw [List.flatMap_cons] at hs'
  apply repCopy hr
  refine ⟨[p.flatMap f,f i],⟨?_,?_⟩,?_⟩
  · change [(p.flatMap f).length,2] = [2*m-2,2]
    rw [hlen]
    congr 1
    omega
  · simpa using List.perm_append_comm.nodup hs'
  intro e he
  simp only [onEdges,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.mem_append] at he
  exact he.elim (hlink p hp e) (hpair i e)

theorem spanningD (hm : 3 ≤ m) :
    antiRamsey (2*m) (D m) ≤ antiRamsey (2*m) (matching m) := by
  apply (threshold _ _ _).mpr
  intro c hq
  have hh : HasRainbowCopy c (matching m) := by
    apply Classical.byContradiction
    intro h
    have := arWitness h
    omega
  obtain ⟨ps,hp,hc⟩ := hh
  have h : rainbow c (onEdges (ps.flatMap pathEdges)) :=
    rainbowOf fun _ _ he hf eq => injectList hc he hf eq
  obtain ⟨R,hr,hs⟩ := extendRainbow h
  obtain ⟨x,y,hl,he⟩ := orientMatching hm (G := R) ⟨ps,hp,hs⟩
  rw [repSize hr,hq] at he
  apply Classical.byContradiction
  intro hf
  have hu := directedBound hm (A := linkArcs R x y) (fun i h => h.1 rfl)
    (by rintro ⟨p,hp',he'⟩;exact hf (directedLift hm hr hl hp' he'))
  unfold dCap at hu
  have hm' : m ≤ antiRamsey (2*m) (matching m) := by
    rw [matchingSpanning hm]
    apply Nat.le_trans _ (Nat.le_max_left _ _)
    unfold K
    have := twiceChoose (2*m-3)
    have := Nat.mul_le_mul_left (2*m-3) (show 3 ≤ 2*m-3 by omega)
    omega
  omega

end
end EvenForest
