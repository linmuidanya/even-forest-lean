import EvenForest.PathBase

namespace EvenForest

open Classical
noncomputable section
variable {n m : Nat}

/- Appendix A, lines 2135–2176. Write r = m - 2. -/
def full (G : Graph n) (X : VSet n) (v : Fin n) :=
  ∀ x, X x → adj G x v
def nonfull (G : Graph n) (X : VSet n) : VSet n :=
  fun y => ¬ X y ∧ ¬ full G X y
def onlyMiss (G : Graph n) (X : VSet n) (y a : Fin n) :=
  X a ∧ ∀ z, X z → (adj G y z ↔ z ≠ a)

structure LowVertex (c : Coloring n) (G : Graph n) (m : Nat) (x : Fin n) : Prop where
  trial : equalityTrial c m
  repr : rep c G
  conn : connected G (allV n)
  low : deg G x = m-2

variable {c : Coloring n} {G : Graph n} {x a : Fin n} {X Y : VSet n} {r : Nat}

theorem lowUnique (hl : LowVertex c G m x) {y z w : Fin n}
    (hz : neighbors G x z) (hw : neighbors G x w)
    (h1 : ¬ adj G y z) (h2 : ¬ adj G y w) : z = w := by
  have hne : x ≠ y := fun he => h1 (he ▸ hz)
  have hd := allCommon hl.trial hl.repr hl.conn hne
  apply Classical.byContradiction
  intro hn
  have h' : common G x y < card (without (neighbors G x) z) := by
    apply cardStrict (x := w) _ ⟨hw,Ne.symm hn⟩ (fun h => h2 h.2)
    exact fun i h => ⟨h.1, fun he => h1 (he ▸ h.2)⟩
  have h'' : card (without (neighbors G x) z) < deg G x :=
    cardStrict (fun _ h => h.1) hz (fun h => h.2 rfl)
  have := hl.low
  omega

theorem lowMissingSize (hl : LowVertex c G m x) (hcl : clique G (neighbors G x)) :
    size (fun e => meets (neighbors G x) e ∧ ¬ G e) =
      card (nonfull G (neighbors G x)) := by
  let U := neighbors G x
  let H : Graph n := fun e => meets U e ∧ ¬ G e
  let f := fun e : Edge n => if U e.val.1 then e.val.2 else e.val.1
  have hp : ∀ e, H e → ¬ U (f e) ∧ ∃ z, U z ∧ ¬ adj G (f e) z ∧ edgeBetween (f e) z = [e] := by
    intro e he
    have h1 : edgeBetween e.val.1 e.val.2 = [e] := by simp [edgeBetween,e.property]
    have h2 : edgeBetween e.val.2 e.val.1 = [e] := by
      have h := e.property
      simp [edgeBetween,h,show ¬ e.val.2.val < e.val.1.val by omega]
    by_cases hu : U e.val.1
    · simp only [f,ite_eq_left hu]
      exact ⟨fun h => he.2 (hcl _ ⟨hu,h⟩),_,hu,
        fun h => he.2 (edgeOfAdj h e (by simp [onEdges,h2])),h2⟩
    simp only [f,ite_eq_right hu]
    exact ⟨hu,_,he.1.resolve_left hu,fun h => he.2 (edgeOfAdj h e (by simp [onEdges,h1])),h1⟩
  have hd : ((edges H).map f).Nodup := by
    apply mappedDistinct (edgeListNodup H)
    intro e he a ha h
    obtain ⟨_,z,hz,hn,heq⟩ := hp e ((memEdges _).mp he)
    obtain ⟨_,w,hw,hn',hp'⟩ := hp a ((memEdges _).mp ha)
    rw [h] at hn heq
    rw [lowUnique hl hz hw hn hn',hp'] at heq
    exact (List.cons.inj heq).1.symm
  change (edges H).length = (vertices (nonfull G U)).length
  rw [← List.length_map (f := f)]
  apply lenAgree hd (distinctVertices _)
  intro y
  rw [List.mem_map,vertexMem]
  constructor
  · rintro ⟨e,he,rfl⟩
    obtain ⟨h,z,hz,hn,_⟩ := hp e ((memEdges _).mp he)
    exact ⟨h,fun hh => hn (adjSym (hh _ hz))⟩
  rintro ⟨hy,hf⟩
  have hz : ∃ z, U z ∧ ¬ adj G z y := by
    apply Classical.byContradiction
    intro hn
    exact hf (fun z h => Classical.byContradiction (fun ha => hn ⟨z,h,ha⟩))
  obtain ⟨z,hz,hn⟩ := hz
  obtain ⟨e,he⟩ := pairExists (show z ≠ y from fun h => hy (h ▸ hz))
  have hm : e ∈ edgeBetween z y := by simp [he]
  have h1 : ¬ G e := fun h => hn ⟨e,hm,h⟩
  refine ⟨e,(memEdges _).mpr ⟨?_,h1⟩,?_⟩
  · rcases pairVertices hm with h|h <;> unfold meets <;> grind
  rcases pairVertices hm with h|h <;> simp [f,h.1,h.2,hz,hy]

theorem lowStructure (hl : LowVertex c G m x) :
    let U := neighbors G x
    let V := outside U
    clique G U ∧ m-2+5 ≤ card V ∧ (∀ v, V v → m-3 ≤ degreeIn G (fun t => U t ∨ t = v) v) ∧
      countIn G V = 3 + card (nonfull G U) ∧ full G U x ∧ degreeIn G V x = 0 := by
  intro U V
  have hm := hl.trial.2.1
  have hn := hl.trial.2.2.1
  have hu : card U = m-2 := hl.low
  have hv : card U + card V = n := cardOutside U
  have hcl : clique G U := by
    intro e he
    apply Classical.byContradiction
    intro hn
    have h : ¬ adj G e.val.1 e.val.2 :=
      fun ha => hn (edgeOfAdj ha _ (by simp [onEdges,edgeBetween,e.property]))
    have heq := lowUnique hl he.1 he.2 (fun ha => adjNe ha rfl) h
    have := e.property
    omega
  refine ⟨hcl,by omega,?_,?_,fun _ h => adjSym h,?_⟩
  · intro v _
    have hc : m-3 ≤ common G x v := by
      by_cases he : x = v
      · subst v
        apply Nat.le_trans (show m-3 ≤ card U by omega)
        exact cardMono (fun _ h => ⟨h,h⟩)
      exact allCommon hl.trial hl.repr hl.conn he
    apply Nat.le_trans hc
    apply cardMono
    rintro w ⟨hw,e,he,hg⟩
    have ht : U w := hw
    refine ⟨e,he,hg,?_⟩
    rcases pairVertices he with h|h <;> simp [endsIn,h.1,h.2,ht]
  · let M := fun e => meets U e ∧ G e
    have h1 : size G = size M + countIn G V :=
      splitSize G M (induced G V)
        (by unfold M induced V outside meets endsIn;grind)
        (by unfold M induced V outside meets endsIn;grind)
    have h2 : size (meets U) = size M + card (nonfull G U) := by
      rw [← lowMissingSize hl hcl]
      exact splitSize _ M _ (by unfold M;grind) (by unfold M;grind)
    have h3 := meetingCount U
    rw [hu,show m-2+1 = m-1 by omega] at h3
    rw [repSize hl.repr,hl.trial.2.2.2] at h1
    unfold L at h1
    omega
  apply Nat.eq_zero_of_not_pos
  intro h
  obtain ⟨w,e,he,hg,hs⟩ := cardPos (S := neighbors (induced G V) x) h
  have hw : U w := ⟨e,he,hg⟩
  rcases (pairEnds he).2.1 with h|h
  · exact hs.1 (h ▸ hw)
  exact hs.2 (h ▸ hw)

/- Hall observation. Paths are already ordered and oriented. The graph R can be
   a representative after exchanging an edge for the host edge xy. -/
def gap (R : Graph n) (U : VSet n) (ps : List (WalkList n)) (i : Nat) : VSet n :=
  fun v => U v ∧ ∃ P Q x y, ps[i]? = some P ∧ ps[i+1]? = some Q ∧
    P.getLast? = some x ∧ Q.head? = some y ∧ adj R x v ∧ adj R y v

def pieces (R : Graph n) (V : VSet n) (ps : List (WalkList n)) (k s : Nat) :=
  ps.length = k ∧ ps.flatten.length = s ∧ ps.flatten.Nodup ∧
    ∀ P ∈ ps, pathOn R V P

def goodGaps (R : Graph n) (U : VSet n) (ps : List (WalkList n)) (r : Nat) :=
  (∀ i, i < r → r-2 ≤ card (gap R U ps i)) ∧
    ∃ i j, i < r ∧ j < r ∧ i ≠ j ∧ r-1 ≤ card (gap R U ps i) ∧
      r-1 ≤ card (gap R U ps j) ∧ unionV (gap R U ps i) (gap R U ps j) = U

def assembly (c : Coloring n) (X : VSet n) (r : Nat) :=
  ∃ R ps, rainbow c R ∧ pieces R (outside X) ps (r+1) (r+4) ∧ goodGaps R X ps r

theorem gapSelection {ps : List (WalkList n)} (hr : 2 ≤ r) (hu : card X = r)
    (hg : goodGaps G X ps r) :
    ∃ f : Fin r → Fin n, (∀ i, gap G X ps i.val (f i)) ∧ ∀ i j, f i = f j → i = j := by
  obtain ⟨hs,i,j,hi,hj,hn,hgi,hgj,he⟩ := hg
  let a : Fin r := ⟨i,hi⟩
  let b : Fin r := ⟨j,hj⟩
  let A : Fin r → VSet n := fun k => gap G X ps k.val
  apply hall A
  intro I
  let U : VSet n := fun x => ∃ k, I k ∧ A k x
  change card I ≤ card U
  have hsub : ∀ k, I k → card (A k) ≤ card U :=
    fun k hk => cardMono (fun x hx => ⟨k,hk,hx⟩)
  have miss (k : Fin r) (hk : ¬ I k) : card I < r := by
    have := cardStrict (S := I) (T := allV r) (fun _ _ => trivial) (x := k) trivial hk
    rw [cardAll] at this; exact this
  by_cases ha : I a
  · by_cases hb : I b
    · have hh : inside X U := by
        intro v hv
        rw [← he] at hv
        exact hv.elim (fun h => ⟨a,ha,h⟩) (fun h => ⟨b,hb,h⟩)
      have := cardMono hh
      have := cardLe I
      omega
    have hh := Nat.le_trans hgi (hsub a ha)
    have := miss b hb
    omega
  by_cases hb : I b
  · have hh := Nat.le_trans hgj (hsub b hb)
    have := miss a ha
    omega
  by_cases hpos : 0 < card I
  · obtain ⟨k,hk⟩ := cardPos hpos
    have hlow := Nat.le_trans (hs k.val k.isLt) (hsub _ hk)
    let J : VSet r := fun v => I v ∨ v = a
    have hs' := cardStrict (S := I) (T := J) (fun _ h => Or.inl h) (x := a) (Or.inr rfl) ha
    have hn' : ¬ J b := fun h => h.elim hb (fun eq => hn (congrArg Fin.val eq.symm))
    have := cardStrict (S := J) (T := allV r) (fun _ _ => trivial) (x := b) trivial hn'
    rw [cardAll] at this
    omega
  omega

theorem joinGapPieces {P : WalkList n} {ps : List (WalkList n)} (f : Fin r → Fin n)
    (hl : ps.length = r) (hd : (P::ps).flatten.Nodup)
    (hp : ∀ T ∈ P::ps, pathOn G (outside X) T)
    (hg : ∀ i, gap G X (P::ps) i.val (f i))
    (hf : ∀ i j, f i = f j → i = j) :
    ∃ Q, pathOn G (allV n) Q ∧ Q.head? = P.head? ∧
      Q.length = (P::ps).flatten.length + r ∧
      ∀ v ∈ Q, v ∈ (P::ps).flatten ∨ ∃ i, v = f i := by
  induction r generalizing P ps with
  | zero =>
    obtain rfl := List.eq_nil_of_length_eq_zero hl
    exact ⟨P,pathWiden (hp P (by simp)) (fun _ _ => trivial),rfl,by simp,
      fun v hv => Or.inl (by simpa using hv)⟩
  | succ k ih =>
    have hP := hp P (by simp)
    obtain ⟨R,ts,rfl⟩ := List.exists_cons_of_ne_nil (l := ps) (by intro h; simp [h] at hl)
    have htail : ∀ T ∈ R::ts, pathOn G (outside X) T :=
      fun T h => hp T (List.mem_cons_of_mem _ h)
    have hdis := List.nodup_append.mp (show (P ++ (R::ts).flatten).Nodup from hd)
    let g := fun i : Fin k => f i.succ
    have hgap (i : Fin k) : gap G X (R::ts) i.val (g i) := by
      obtain ⟨hx,U,V,u,v,h1,h2,hu,hv,h3,h4⟩ := hg i.succ
      exact ⟨hx,U,V,u,v,h1,h2,hu,hv,h3,h4⟩
    obtain ⟨Q,hQ,he,hq,hm⟩ := ih g (by simpa using hl) hdis.2.1 htail hgap
      (fun i j hij => Fin.succ_inj.mp (hf _ _ hij))
    obtain ⟨hx,U,V,u,v,h1,h2,hu,hv,h3,h4⟩ := hg 0
    change some P = some U at h1
    change some R = some V at h2
    obtain rfl := Option.some.inj h1
    obtain rfl := Option.some.inj h2
    have hn : f 0 ∉ Q := by
      intro h
      rcases hm _ h with h | ⟨i,hi⟩
      · obtain ⟨T,ht,ht'⟩ := List.mem_flatten.mp h
        exact (htail _ ht).2.2.1 _ ht' hx
      have heq := congrArg Fin.val (hf 0 i.succ hi)
      simp at heq
    have ht := pathPrepend hQ (he.trans hv) (adjSym h4) trivial hn
    have hnd : (P ++ f 0 :: Q).Nodup := by
      apply List.nodup_append.mpr
      refine ⟨hP.2.1,ht.2.1,?_⟩
      rintro a ha b hb rfl
      have hou := hP.2.2.1 _ ha
      rcases List.mem_cons.mp hb with he' | h'
      · exact hou (he'.symm ▸ hx)
      rcases hm _ h' with hm' | ⟨i,rfl⟩
      · exact hdis.2.2 _ ha _ hm' rfl
      exact hou (hgap i).1
    refine ⟨P ++ f 0 :: Q,⟨by simp,hnd,fun _ _ => trivial,
      linkJoin hP.2.2.2 ht.2.2.2 hu rfl h3⟩,?_,?_,?_⟩
    · rw [List.head?_append,List.head?_eq_some_head hP.1];rfl
    · rw [List.flatten_cons,List.length_append,List.length_append,List.length_cons]
      omega
    intro w hw
    rw [List.flatten_cons,List.mem_append]
    rcases List.mem_append.mp hw with h|h
    · exact Or.inl (Or.inl h)
    rcases List.mem_cons.mp h with h|h
    · exact Or.inr ⟨0,h⟩
    rcases hm _ h with h|⟨i,hi⟩
    · exact Or.inl (Or.inr h)
    exact Or.inr ⟨i.succ,hi⟩

theorem hallAssembly (hr : 2 ≤ r) (hu : card X = r) (ha : assembly c X r) :
    HasRainbowCopy c [2*r+4] := by
  obtain ⟨R,ps,hR,⟨hl,hs,hd,hp⟩,hg⟩ := ha
  obtain ⟨f,hg',hf⟩ := gapSelection hr hu hg
  obtain ⟨P,ts,rfl⟩ := List.exists_cons_of_ne_nil (l := ps) (by intro h;simp [h] at hl)
  obtain ⟨Q,hQ,_,hql,_⟩ := joinGapPieces f (by simpa using hl) hd hp hg' hf
  obtain ⟨G,hr',hsub⟩ := extendRainbow hR
  have h : pathOn G (allV n) Q :=
    ⟨hQ.1,hQ.2.1,hQ.2.2.1,fun e he => hsub _ (hQ.2.2.2 e he)⟩
  exact repCopy hr' (copyPath ⟨Q,h,by omega⟩)

-- P₄ branch. Lines 2155–2161, including the exceptional six vertices.
theorem lowRemoveSize (hx : Y x) : card (without Y x) + 1 = card Y := by
  have h1 : card (without Y x) < card Y :=
    cardStrict (fun _ h => h.1) hx (fun h => h.2 rfl)
  have h2 : card Y ≤ card (without Y x)+1 := by
    apply lenSubset (distinctVertices Y) (r := x :: vertices (without Y x))
    intro i hi
    by_cases he : i = x
    · exact List.mem_cons.mpr (Or.inl he)
    exact List.mem_cons_of_mem _ (vertexMem.mpr ⟨vertexMem.mp hi,he⟩)
  omega

theorem lowRemoveCount (G : Graph n) (Y : VSet n) (x : Fin n) :
    countIn G Y ≤ countIn G (without Y x) + degreeIn G Y x := by
  have hc := splitSize (induced G Y) (induced G (without Y x))
    (fun e => induced G Y e ∧ incident e x)
    (by unfold induced endsIn without incident;grind)
    (by unfold induced endsIn without incident;grind)
  exact Nat.le_trans (Nat.le_of_eq hc) (Nat.add_le_add_left (incidentBound _ _) _)

theorem fourObstruction (hl : LowVertex c G m x)
    (hp : hasPath G (outside (neighbors G x)) 4) :
    let U := neighbors G x
    let V := outside U
    assembly c U (m-2) ∨ ∃ a, U a ∧ (∀ y, V y → y ≠ x → onlyMiss G U y a) ∧
      countIn G (without V x) = card V+2 := by sorry

theorem sixNineEdges (hs : card Y = 6) (he : 9 ≤ countIn G Y) : hasPath G Y 5 := by
  let H := induced G Y
  by_cases hd : ∃ x, Y x ∧ deg H x ≤ 1
  · obtain ⟨x,hx,h⟩ := hd
    have ht : card (without Y x) = 5 := by have := lowRemoveSize hx;omega
    have h1 : countIn G Y ≤ countIn G (without Y x) + deg H x := lowRemoveCount G Y x
    have hm : missing G (without Y x) ≤ card (without Y x)-3 := by
      unfold missing
      rw [ht,show chooseTwo 5 = 10 by decide]
      omega
    obtain ⟨P,hp,hl⟩ := denseHamilton (by omega) hm
    rw [ht] at hl
    exact ⟨P,⟨by intro h;simp [h] at hl,hp.2.1,fun _ h => (hp.2.2.1 _ h).1,
      (linkSplit (Q := P.take 1) hp.2.2.2).1⟩,hl⟩
  have hd' (x : Fin n) (hx : Y x) : 2 ≤ deg H x :=
    Nat.le_of_not_gt fun h => hd ⟨x,hx,by omega⟩
  have hin {i j : Fin n} (h : adj H i j) : Y j := by
    obtain ⟨e,he,_,hE⟩ := h
    rcases (pairEnds he).2.1 with rfl|rfl
    · exact hE.1
    exact hE.2
  obtain ⟨x,hx⟩ := cardPos (S := Y) (by omega)
  obtain ⟨S,hc,hx'⟩ := componentAt H hx
  have hl : deg H x < card S :=
    cardStrict (fun _ h => hc.2.2 _ _ hx' (hin h) h) hx' (fun h => adjNe h rfl)
  have hl' := hd' x hx
  have h5 : 5 ≤ card S := by
    apply Classical.byContradiction
    intro hn
    let T := diffV Y S
    have ht : card S + card T ≤ card Y :=
      disjointCard (fun _ h h' => h'.2 h) hc.1 (fun _ h => h.1)
    have hb : countIn G Y ≤ chooseTwo (card S) + chooseTwo (card T) := by
      rw [← cliqueCount,← cliqueCount]
      have h := lenSubset (edgeListNodup H) (r := edges (endsIn S) ++ edges (endsIn T))
        (by
          intro e he
          have hg := (memEdges e).mp he
          have h1 := hg.2.1
          have h2 := hg.2.2
          have h3 := hc.2.2 (y := e.val.2) (x := e.val.1)
          have h4 := hc.2.2 (y := e.val.1) (x := e.val.2)
          rw [List.mem_append,memEdges,memEdges]
          by_cases ha : S e.val.1
          · exact Or.inl ⟨ha,h3 ha h2 (edgeAdj hg)⟩
          exact Or.inr ⟨⟨h1,ha⟩,h2,fun h => ha (h4 h h1 (adjSym (edgeAdj hg)))⟩)
      rw [List.length_append] at h
      exact h
    have hc : card S = 3 ∨ card S = 4 := by omega
    have hT : card T = 0 ∨ card T = 1 ∨ card T = 2 ∨ card T = 3 := by omega
    rcases hc with h|h <;> rcases hT with t|t|t|t <;> simp [h,t,chooseTwo] at hb <;> omega
  have hc' : component H (allV n) S :=
    ⟨fun _ _ => trivial,hc.2.1,fun _ _ hi _ h => hc.2.2 _ _ hi (hin h) h⟩
  obtain ⟨P,hp⟩ := getLongest H hx'
  have hlen : 5 ≤ P.length := by
    apply Classical.byContradiction
    intro hn
    have hh := List.head?_eq_some_head hp.1.1
    have ht := List.getLast?_eq_some_getLast hp.1.1
    have h1 := hd' _ (hc.1 _ (hp.1.2.2.1 _ (List.mem_of_head? hh)))
    have h2 := hd' _ (hc.1 _ (hp.1.2.2.1 _ (List.mem_of_getLast? ht)))
    obtain ⟨Q,i,j,hq,hperm,hi,hj,ha⟩ := closeLongest hc' hp hh ht (by omega)
    have := longestSpans hc.2.1 hq hi hj ha
    have := hperm.length_eq
    omega
  obtain ⟨Q,hq,hql⟩ := pathLengthDown hp.1 (by decide) hlen
  exact ⟨Q,⟨hq.1,hq.2.1,fun _ h => hc.1 _ (hq.2.2.1 _ h),fun _ h => (hq.2.2.2 _ h).1⟩,hql⟩

theorem fourEdgeForest (hl : LowVertex c G m x)
    (hp : hasPath G (outside (neighbors G x)) 4)
    (he : countIn G (without (outside (neighbors G x)) x) = card (outside (neighbors G x))+2) :
    ∃ ps, pieces G (without (outside (neighbors G x)) x) ps (m-3) (m+1) := by sorry

theorem fourFinish (hl : LowVertex c G m x) (hp : hasPath G (outside (neighbors G x)) 4) :
    HasRainbowCopy c [2*m] := by sorry

-- The P₄-free branches, lines 2163–2173.
def isMatching (G : Graph n) (Y : VSet n) := ∀ y, Y y → degreeIn G Y y ≤ 1
def forkAndEdge (G : Graph n) (Y : VSet n) :=
  ∃ P Q, pathOn G Y P ∧ P.length = 3 ∧ pathOn G Y Q ∧ Q.length = 2 ∧ apart (verts P) (verts Q)
def active (G : Graph n) (Y : VSet n) : VSet n :=
  fun y => Y y ∧ 0 < degreeIn G Y y
def triangle (G : Graph n) (B : VSet n) := card B = 3 ∧ clique G B

theorem noFourClassification (hp : ¬ hasPath G Y 4) :
    (∀ B, component G Y B → card B = 1 ∨ star G B ∨ triangle G B) ∧
    (isMatching G Y ∨ forkAndEdge G Y ∨ star G (active G Y) ∨ triangle G (active G Y)) := by sorry

theorem matchingAssembly (hl : LowVertex c G m x) (hm : isMatching G (outside (neighbors G x))) :
    assembly c (neighbors G x) (m-2) := by sorry

theorem forkAssembly (hl : LowVertex c G m x) (hp : ¬ hasPath G (outside (neighbors G x)) 4)
    (hf : forkAndEdge G (outside (neighbors G x))) :
    assembly c (neighbors G x) (m-2) := by sorry

theorem starTriangleAssembly (hl : LowVertex c G m x)
    (hs : star G (active G (outside (neighbors G x))) ∨
      triangle G (active G (outside (neighbors G x)))) :
    let U := neighbors G x
    ∃ y e ps, ¬ U y ∧ full G U y ∧ e ∈ edgeBetween x y ∧
      pieces (swapIn c G e) (outside U) ps (m-1) (m+2) ∧
      goodGaps (swapIn c G e) U ps (m-2) := by sorry

theorem equalityMin (ht : equalityTrial c m) (hr : rep c G) (hg : connected G (allV n)) :
    m-1 ≤ minDeg G := by
  have hm := ht.2.1
  have hn := ht.1.1.2.1
  apply minLower (by omega)
  intro v
  have hc : ∃ y, adj G v y := by
    apply Classical.byContradiction
    intro h
    have hs := propagate hg (x := v) (T := fun z => z = v) trivial rfl
      (by rintro i j rfl _ _ ha; exact False.elim (h ⟨_,ha⟩))
    have hle : card (allV n) ≤ 1 :=
      lenSubset (distinctVertices _) (r := [v]) fun z _ => List.mem_singleton.mpr (hs z trivial)
    rw [cardAll] at hle;omega
  obtain ⟨y,hy⟩ := hc
  have hd := triangleLower ht hr hg hy
  have h' : common G v y < deg G v := cardStrict
    (fun _ h => h.1) (x := y) hy (fun h => adjNe h.2 rfl)
  apply Classical.byContradiction
  intro hlow
  have hl : LowVertex c G m v := ⟨ht,hr,hg,by omega⟩
  have hf := ht.1.1.2.2.2
  by_cases hp : hasPath G (outside (neighbors G v)) 4
  · exact hf (fourFinish hl hp)
  have he : card (neighbors G v) = m-2 := hl.low
  apply hf
  rw [show 2*m = 2*(m-2)+4 by omega]
  apply hallAssembly (by omega) he
  rcases (noFourClassification hp).2 with h|h|h
  · exact matchingAssembly hl h
  · exact forkAssembly hl hp h
  obtain ⟨_,e,ps,_,_,_,hc',hh⟩ := starTriangleAssembly hl h
  refine ⟨_,ps,(exchange hr e).1,?_,hh⟩
  rw [show m-2+1 = m-1 by omega,show m-2+4 = m+2 by omega]
  exact hc'

end
end EvenForest
