import EvenForest.Positions

namespace EvenForest

open Classical
noncomputable section
variable {n m : Nat}

/- External inputs in the forms used by §§3–4 and Appendix A.
   Cited results are tracked individually in COVERAGE.md. -/
variable {k p q r t : Nat} {G : Graph n} {S : VSet n} {c : Coloring n}

-- §3.1, (3.3), (3.4), and Appendix A, FKLV 2.3, 4.6 and 3.1 for odd k.
theorem kopylovCycle (hc : twoConnected G S) (hn : k ≤ card S)
    (hk : 5 ≤ k) (hcirc : circBelow G S k) :
    countIn G S ≤ max (h (card S) k 2) (h (card S) k ((k-1)/2)) := by sorry

theorem fklvStability (hc : twoConnected G S) (hn : k ≤ card S)
    (hk : 9 ≤ k) (ho : k%2 = 1) (hcirc : circBelow G S k)
    (he : stability (card S) k < countIn G S) :
    inH G S k 2 ∨ inH G S k ((k-1)/2) := by sorry

theorem fklvDense (ht : 4 ≤ t) (hn : 2*t+1 ≤ card S) (hh : inH G S (2*t+1) t)
    (he : h (card S) (2*t+1) (t-1) < countIn G S) :
    nearBipartite G S t (t+1) (t-3) := by sorry

theorem fklvLift (ht : 4 ≤ t) {x y : Fin n} (hx : S x) (hy : S y) (he : adj G x y)
    (h1 : twoConnected G S) (h2 : twoConnected (contract G x y) (without S y))
    (hc : circBelow G S (2*t+1))
    (hb : nearBipartite (contract G x y) (without S y) t (t+1) (t-3)) :
    nearBipartite G S t (t+1) (t-3) := by sorry

-- Montellano-Ballesteros and Neumann-Lara, Woodall, Faudree–Schelp/Kopylov.
theorem cycleFormula (hk : 3 ≤ k) (hn : k ≤ n) (hd : n = q*(k-1)+r) (hr : r < k-1) :
    cycleAR n k = q*chooseTwo (k-1)+chooseTwo r + (n+k-2)/(k-1) - 1 := by sorry

theorem woodall (hk : 3 ≤ k) (hd : card S = 1+q*(k-2)+r) (hr : r < k-2)
    (hc : circBelow G S k) : countIn G S ≤ q*chooseTwo (k-1)+chooseTwo (r+1) := by sorry

theorem faudreeSchelp (hk : 2 ≤ k) (hd : n = q*(k-1)+r) (hr : r < k-1) :
    exPath n k = q*chooseTwo (k-1)+chooseTwo r := by sorry

-- §4.1 and Appendix A. Erdős–Gallai, Kopylov/BGLS, Ore.
theorem egVertexDelete (G : Graph n) (S : VSet n) (x : Fin n) :
    countIn G S ≤ countIn G (without S x) + degreeIn G S x := by
  let I : Graph n := fun e => induced G S e ∧ incident e x
  have hs : countIn G S = countIn G (without S x) + size I := by
    apply splitSize
    · intro e
      unfold I induced endsIn without incident
      grind
    intro e h h'
    have hh := h'.2
    unfold induced endsIn without at h
    unfold incident at hh
    grind
  rw [hs]
  exact Nat.add_le_add_left (incidentBound _ _) _

theorem egComponentSplit {B : VSet n} (hb : component (induced G S) (allV n) B)
    (hs : inside B S) :
    countIn G S = countIn G B + countIn G (diffV S B) ∧
      card S = card B + card (diffV S B) := by
  constructor
  · apply splitSize
    · intro e
      constructor
      · intro h
        have ha := edgeAdj h
        by_cases h1 : B e.val.1
        · exact Or.inl ⟨h.1,h1,hb.2.2 _ _ h1 trivial ha⟩
        exact Or.inr ⟨h.1,⟨h.2.1,h1⟩,h.2.2,fun h2 => h1 (hb.2.2 _ _ h2 trivial (adjSym ha))⟩
      rintro (h|h)
      · exact ⟨h.1,hs _ h.2.1,hs _ h.2.2⟩
      exact ⟨h.1,h.2.1.1,h.2.2.1⟩
    exact fun _ h h' => h'.2.1.2 h.2.1
  change (vertices S).length = (vertices B).length + (vertices (diffV S B)).length
  rw [← List.length_append]
  refine lenAgree (distinctVertices _) (List.nodup_append.mpr
    ⟨distinctVertices _,distinctVertices _,?_⟩) ?_
  · rintro i hi j hj rfl
    exact (vertexMem.mp hj).2 (vertexMem.mp hi)
  intro v
  simp [diffV]
  have := hs v
  grind

theorem egHighComponent {B : VSet n}
    (hb : component (induced G S) (allV n) B) (hs : inside B S)
    (hl : ∀ P, pathOn G S P → P.length ≤ k)
    (hd : ∀ x, S x → k ≤ 2 * degreeIn G S x) :
    2*countIn G B + card B ≤ k * card B := by
  obtain ⟨z,hz⟩ := hb.2.1.1
  obtain ⟨P,hp⟩ := getLongest (induced G S) hz
  have hlen : P.length ≤ k := hl P
    ⟨hp.1.1,hp.1.2.1,fun v h => hs v (hp.1.2.2.1 v h),fun e h => (hp.1.2.2.2 e h).1⟩
  have hh := List.head?_eq_some_head hp.1.1
  have ht := List.getLast?_eq_some_getLast hp.1.1
  have h1 := hd _ (hs _ (hp.1.2.2.1 _ (List.mem_of_head? hh)))
  have h2 := hd _ (hs _ (hp.1.2.2.1 _ (List.mem_of_getLast? ht)))
  unfold degreeIn at h1 h2
  obtain ⟨Q,i,j,hq,he,hx,hy,ha⟩ := closeLongest hb hp hh ht (by omega)
  have hle := longestSpans hb.2.1 hq hx hy ha
  rw [← he.length_eq] at hle
  have hmax : countIn G B ≤ chooseTwo (card B) := by
    rw [← cliqueCount]
    exact lenSubset (edgeListNodup (induced G B)) (r := edges (endsIn B))
      (fun e h => (memEdges _).mpr ((memEdges _).mp h).2)
  have hmul := Nat.mul_le_mul_right (card B) (show card B ≤ k by omega)
  have hsq := twiceChoose (card B)
  omega

theorem egPathBound (hl : ∀ P, pathOn G S P → P.length ≤ k) :
    2*countIn G S + card S ≤ k * card S := by
  generalize he : card S = t
  induction t using Nat.strongRecOn generalizing S with
  | ind t ih =>
    by_cases hem : t = 0
    · have h : edges (induced G S) = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro e h
        have hh : 0 < card S := List.length_pos_of_mem
          (vertexMem.mpr ((memEdges _).mp h).2.1)
        omega
      simp [hem,countIn,size,h]
    by_cases hlow : ∃ x, S x ∧ 2*degreeIn G S x < k
    · obtain ⟨x,hx,hd⟩ := hlow
      have hs : card (without S x)+1 = t := by
        have hh : (x :: vertices (without S x)).Nodup := by simp [without,distinctVertices]
        rw [← he]
        exact lenAgree hh (distinctVertices S) (by intro v;simp [without];grind)
      have hbound := ih (card (without S x)) (by omega) (S := without S x)
        (fun _ hp => hl _ (pathWiden hp (fun _ h => h.1))) rfl
      have hdel := egVertexDelete G S x
      rw [← hs,Nat.mul_succ]
      omega
    obtain ⟨x,hx⟩ := cardPos (S := S) (by omega)
    obtain ⟨B,hb,hbx⟩ := componentAt (induced G S) (S := allV n) (x := x) trivial
    have hs : inside B S := by
      apply propagate hb.2.1 hbx hx
      rintro i j _ _ _ ⟨e,hm,_,h1,h2⟩
      rcases (pairEnds hm).2.1 with rfl|rfl
      · exact h1
      exact h2
    have hh := egHighComponent hb hs hl (fun z hz =>
      Nat.le_of_not_gt (fun h => hlow ⟨z,hz,h⟩))
    obtain ⟨h1,h2⟩ := egComponentSplit hb hs
    have hpos : 0 < card B := List.length_pos_of_mem (vertexMem.mpr hbx)
    have hbound := ih (card (diffV S B)) (by omega) (S := diffV S B)
      (fun _ hp => hl _ (pathWiden hp (fun _ h => h.1))) rfl
    rw [← he,h2,Nat.mul_add k]
    omega

theorem egPath {P : WalkList n} (hl : longest G S P) :
    2*countIn G S + card S ≤ P.length * card S :=
  egPathBound hl.2

theorem egCycle {P : WalkList n} (hl : longestCycle G S P) :
    2*countIn G S ≤ P.length * (card S-1) := by sorry

theorem connectedPathBound (hc : connected G S) (hp : 4 ≤ p) (hb : p+1 ≤ card S)
    (hno : ¬ hasPath G S (p+1)) :
    countIn G S ≤ max (h (card S) p 1) (h (card S) p ((p-1)/2)) := by sorry

theorem ore (hs : 3 ≤ card S)
    (hd : ∀ x y, S x → S y → x ≠ y → ¬ adj G x y →
      card S ≤ degreeIn G S x + degreeIn G S y) : hasCycle G S (card S) := by
  let H := induced G S
  have hin : ∀ u v, adj H u v → S v := by
    rintro u v ⟨e,h,_,he⟩
    rcases (pairEnds h).2.1 with rfl|rfl
    · exact he.1
    exact he.2
  have had : ∀ u v, S u → S v → adj G u v → adj H u v := by
    rintro u v hu hv ⟨e,h,he⟩
    have := pairVertices h
    exact ⟨e,h,he,by unfold endsIn;grind⟩
  obtain ⟨z,hz⟩ := cardPos (S := S) (by omega)
  obtain ⟨B,hb,hz'⟩ := componentAt H hz
  have heq : B = S := by
    apply funext
    intro y
    apply propext
    refine ⟨hb.1 _,fun hy => ?_⟩
    apply Classical.byContradiction
    intro hn
    have hne : z ≠ y := fun h => hn (h ▸ hz')
    have hno : ¬ adj H z y := fun h => hn (hb.2.2 _ _ hz' hy h)
    have hsum : card S ≤ deg H z + deg H y :=
      hd z y hz hy hne (fun h => hno (had z y hz hy h))
    have ha : apart (neighbors H z) (neighbors H y) := by
      intro v hv hw
      have hv' := hb.2.2 _ _ hz' (hin _ _ hv) hv
      exact hn (hb.2.2 _ _ hv' hy (adjSym hw))
    have h1 : inside (neighbors H z) (without S z) :=
      fun _ h => ⟨hin _ _ h,(adjNe h).symm⟩
    have h2 : inside (neighbors H y) (without S z) := by
      intro v h
      refine ⟨hin _ _ h,?_⟩
      intro eq
      subst v
      exact hno (adjSym h)
    have hle : deg H z + deg H y ≤ card (without S z) := disjointCard ha h1 h2
    have hlt : card (without S z) < card S :=
      cardStrict (fun _ h => h.1) hz (fun h => h.2 rfl)
    omega
  subst B
  have hc : component H (allV n) S :=
    ⟨fun _ _ => trivial,hb.2.1,fun _ _ _ _ h => hin _ _ h⟩
  obtain ⟨P,hp⟩ := getLongest H hz
  have hlen : 2 ≤ P.length := by
    have ht : ∃ y, S y ∧ z ≠ y := by
      apply Classical.byContradiction
      intro h
      have hu : card S ≤ 1 := lenSubset (distinctVertices S) (r := [z])
        (fun v hv => List.mem_singleton.mpr (by
          apply Classical.byContradiction
          intro hn
          exact h ⟨v,vertexMem.mp hv,Ne.symm hn⟩))
      omega
    obtain ⟨y,hy,hne⟩ := ht
    obtain ⟨Q,hq,h1,h2⟩ := hb.2.1.2 _ _ hz hy
    apply Nat.le_trans _ (hp.2 _ hq)
    match Q with
    | [] => simp at h1
    | [v] => simp at h1 h2;grind
    | v::u::t => simp
  have hlen' : P.length ≤ card S := by
    rw [← cardList hp.1.2.1]
    exact cardMono hp.1.2.2.1
  have hl := List.head?_eq_some_head hp.1.1
  have hr := List.getLast?_eq_some_getLast hp.1.1
  have hcycle : ∃ Q i j, longest H S Q ∧ P.Perm Q ∧ Q.head? = some i ∧
      Q.getLast? = some j ∧ adj H j i := by
    have hx := hp.1.2.2.1 _ (List.mem_of_head? hl)
    have hy := hp.1.2.2.1 _ (List.mem_of_getLast? hr)
    by_cases h : adj G (P.head hp.1.1) (P.getLast hp.1.1)
    · exact ⟨P,_,_,hp,List.Perm.refl _,hl,hr,adjSym (had _ _ hx hy h)⟩
    have hne : P.head hp.1.1 ≠ P.getLast hp.1.1 := by
      intro he
      rw [List.head?_eq_getElem?,he] at hl
      rw [List.getLast?_eq_getElem?] at hr
      have := indexUnique hp.1.2.1 hl hr
      omega
    exact closeLongest hc hp hl hr (Nat.le_trans hlen' (hd _ _ hx hy hne h))
  obtain ⟨Q,i,j,hq,hperm,h1,h2,ha⟩ := hcycle
  have hlq := longestSpans hb.2.1 hq h1 h2 ha
  have hle := hperm.length_eq
  refine ⟨Q,⟨by omega,hq.1.2.1,hq.1.2.2.1,?_⟩,by omega⟩
  have hh : linked H (Q ++ Q.take 1) := by
    rw [List.take_one,h1]
    exact linkJoin hq.1.2.2.2 (Q := [i])
      (by simp [linked,subgraph,pathGraph,onEdges,pathEdges]) h2 rfl ha
  exact fun e he => (hh e he).1

-- Appendix A, Hall's theorem for finite lists of choices.
theorem hall (A : Fin r → VSet n)
    (hh : ∀ I : VSet r, card I ≤ card (n := n) (fun x => ∃ i, I i ∧ A i x)) :
    ∃ f : Fin r → Fin n, (∀ i, A i (f i)) ∧ ∀ i j, f i = f j → i = j := by sorry

/- §3.1, (3.2). A partition lists all nonempty classes exactly once. -/
abbrev Parts (n : Nat) := List (VSet n)
def partition (P : Parts n) :=
  P.Nodup ∧ (∀ S ∈ P, ∃ x, S x) ∧ (∀ x, ∃ S ∈ P, S x) ∧
  ∀ S ∈ P, ∀ T ∈ P, S ≠ T → apart S T
def crossing (P : Parts n) : Graph n := fun e => ¬ ∃ S ∈ P, endsIn S e
def crossCount (c : Coloring n) (P : Parts n) := (colors c (crossing P)).length
def cost (c : Coloring n) (P : Parts n) := n - P.length + crossCount c P
def rankColors (c : Coloring n) := maxUpTo n fun j =>
  ∃ G, forest G ∧ rainbow c G ∧ size G = j
def componentsOf (G : Graph n) (P : Parts n) :=
  partition P ∧ ∀ S ∈ P, component G (allV n) S
def colorDefect (c : Coloring n) := maxUpTo n fun j =>
  ∃ (I : List Nat) (P : Parts n), I.Nodup ∧ componentsOf (discard c (complete n) I) P ∧
    j + I.length = P.length

-- External Suzuki criterion and the Edmonds specialization (3.2).
theorem suzukiForest (c : Coloring n) : n - rankColors c = colorDefect c := by sorry

theorem partitionFormula (c : Coloring n) :
    (∃ P, partition P ∧ cost c P = rankColors c) ∧
    ∀ P, partition P → rankColors c ≤ cost c P := by sorry

theorem spanningCriterion (hn : 1 ≤ n) :
    connectedRep c ↔ ∀ P, partition P → P.length ≤ crossCount c P + 1 := by sorry

-- Internal consequences, lines 1087–1090, 1681 and 2035.
def internalRep (c : Coloring n) (P : Parts n) (G : Graph n) :=
  partition P ∧ rainbow c G ∧ (∀ S ∈ P, connected G S) ∧
  (∀ e, G e → ¬ crossing P e ∧ c e ∉ colors c (crossing P)) ∧
  ∀ e, c e ∉ colors c (crossing P) → ∃ f, G f ∧ c f = c e

theorem tightPartition {P : Parts n} (hp : partition P) (he : cost c P = rankColors c)
    (hf : forest G) (hr : rainbow c G) (hm : size G = rankColors c) :
    (∀ S ∈ P, connected G S) ∧ (∀ e, crossing P e → ∃ f, G f ∧ crossing P f ∧ c f = c e) ∧
    ∃ R, internalRep c P R ∧ ∀ e, G e → ¬ crossing P e → R e := by sorry

theorem partitionSize {P : Parts n} (hp : partition P) (hn : 0 < n) : P.length ≤ n := by
  let f : VSet n → Fin n := fun S => if h : S ∈ P then Classical.choose (hp.2.1 S h) else ⟨0,hn⟩
  have hf : ∀ S ∈ P, S (f S) := by
    intro S h
    simp only [f,h,↓reduceDIte]
    exact Classical.choose_spec (hp.2.1 S h)
  have hh := mappedDistinct (f := f) hp.1 (by
    intro S hs T ht he
    apply Classical.byContradiction
    intro h
    exact hp.2.2.2 S hs T ht h _ (hf S hs) (he.symm ▸ hf T ht))
  have := lenSubset hh (r := List.finRange n) fun z _ => List.mem_finRange z
  simpa using this

theorem rankAttained (c : Coloring n) :
    ∃ G, forest G ∧ rainbow c G ∧ size G = rankColors c := by
  let p := fun j => ∃ G, forest G ∧ rainbow c G ∧ size G = j
  have hz : p 0 := by
    refine ⟨fun _ => False,?_,rainbowOf (by simp),by simp [size,edges]⟩
    intro q hq
    obtain ⟨hl,hd,_,he⟩ := hq
    match q with
    | [] | [_] => simp
    | x::y::t =>
      obtain ⟨e,h⟩ := pairExists (x := x) (y := y) (by simp at hd;grind)
      exact False.elim (he e (by simp [cycleGraph,pathGraph,onEdges,pathEdges,h]))
  have hw (l : List Nat) (k : Nat) (hk : p k) :
      p (l.foldl (fun a b => if p b then max a b else a) k) := by
    induction l generalizing k with
    | nil => exact hk
    | cons x l ih =>
      rw [List.foldl_cons]
      apply ih
      split
      · rename_i hx
        rcases Nat.le_total k x with h|h
        · rw [Nat.max_eq_right h];exact hx
        rw [Nat.max_eq_left h];exact hk
      exact hk
  exact hw (List.range (n+1)) 0 hz

theorem internalCount {P : Parts n} (hr : internalRep c P G) :
    size G + crossCount c P = UsesColors c := by
  let l := (edges G).map c
  let r := colors c (crossing P)
  have hd : (l ++ r).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨hr.2.1,distinctErase _,?_⟩
    rintro i hi j hj rfl
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hi
    exact (hr.2.2.2.1 _ ((memEdges _).mp he)).2 hj
  have h := lenAgree hd (show (colors c (complete n)).Nodup from distinctErase _) (by
    intro i
    rw [List.mem_append,memColors,memColors]
    constructor
    · rintro (hi|hi)
      · obtain ⟨e,_,rfl⟩ := List.mem_map.mp hi;exact ⟨e,trivial,rfl⟩
      obtain ⟨e,_,rfl⟩ := hi;exact ⟨e,trivial,rfl⟩
    rintro ⟨e,_,rfl⟩
    by_cases hc : c e ∈ r
    · exact Or.inr ((memColors _).mp hc)
    obtain ⟨f,hf,he⟩ := hr.2.2.2.2 _ hc
    exact Or.inl (List.mem_map.mpr ⟨f,(memEdges _).mpr hf,he⟩))
  unfold l at h
  rw [List.length_append,List.length_map,paletteSize] at h
  exact h

theorem badPartition (hn : 2 ≤ n) (hc : ¬ connectedRep c) :
    ∃ P R, internalRep c P R ∧ 2 ≤ P.length ∧ crossCount c P + 2 ≤ P.length ∧
      size R + crossCount c P = UsesColors c := by
  obtain ⟨⟨P,hp,he⟩,hl⟩ := partitionFormula c
  obtain ⟨G,hf,hr,hm⟩ := rankAttained c
  obtain ⟨R,hi,_⟩ := (tightPartition hp he hf hr hm).2.2
  have hgap : crossCount c P + 2 ≤ P.length := by
    apply Classical.byContradiction
    intro h
    apply hc
    apply (spanningCriterion (by omega)).mpr
    intro T ht
    have hT := hl T ht
    have := partitionSize ht (by omega)
    unfold cost at he hT
    omega
  exact ⟨P,R,hi,by omega,hgap,internalCount hi⟩

end
end EvenForest
