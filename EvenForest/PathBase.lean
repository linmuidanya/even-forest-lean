import EvenForest.LongPath

namespace EvenForest

open Classical
noncomputable section
variable {n m : Nat}

/- Appendix A, lines 2001–2133. Yuan's even-path formula, initial orders. -/
def pathColors (m n : Nat) := max (C m+1) (L m n+2)
def pathStart (m : Nat) := if m = 3 then 6 else pairStart m
def pathTrial (c : Coloring n) (m : Nat) :=
  3 ≤ m ∧ 2*m ≤ n ∧ UsesColors c = pathColors m n ∧ avoids c [2*m]
def initialTrial (c : Coloring n) (m : Nat) := pathTrial c m ∧ n ≤ pathStart m
def equalityTrial (c : Coloring n) (m : Nat) :=
  initialTrial c m ∧ 4 ≤ m ∧ 5*m-3 ≤ 2*n ∧ UsesColors c = L m n+2

variable {c : Coloring n} {G : Graph n} {S X Y : VSet n} {x y : Fin n}

-- The outside edges get two fresh colors, both used.
def pathColor (S : VSet n) (f : Edge n) : Coloring n :=
  fun e => if meets S e then edgeCode e else if e = f then 1 else 0


theorem pathPalette (hm : 3 ≤ m) (hn : 2*m ≤ n) (hs : card S = m-2)
    {f : Edge n} (hf : endsIn (outside S) f) : UsesColors (pathColor S f) = L m n+1 := by
  let T : VSet n := fun v => v = f.val.1 ∨ S v
  have ht : card T ≤ card S+1 := by
    exact lenSubset (distinctVertices T) (r := f.val.1 :: vertices S) fun x hx =>
      List.mem_cons.mpr ((vertexMem.mp hx).imp_right vertexMem.mpr)
  obtain ⟨g,hg⟩ := outsidePair (S := T) (by omega)
  have hgf : g ≠ f := fun he => hg.1 (Or.inl (congrArg (fun e : Edge n => e.val.1) he))
  have hg' : ¬ meets S g := fun h => h.elim (fun h' => hg.1 (Or.inr h')) (fun h' => hg.2 (Or.inr h'))
  have hf' : ¬ meets S f := fun h => h.elim hf.1 hf.2
  have hn' : (1::colors (linearColor S) (complete n)).Nodup := by
    apply List.nodup_cons.mpr
    refine ⟨?_,distinctErase _⟩
    rw [memColors]
    rintro ⟨e,_,he⟩
    unfold linearColor edgeCode at he
    split at he <;> omega
  have he : (colors (pathColor S f) (complete n)).length =
      (1::colors (linearColor S) (complete n)).length := by
    apply lenAgree (show (colors (pathColor S f) (complete n)).Nodup from distinctErase _) hn'
    intro i
    rw [List.mem_cons,memColors,memColors]
    constructor
    · rintro ⟨e,_,rfl⟩
      by_cases h : e = f
      · exact Or.inl (by simp [pathColor,h,hf'])
      exact Or.inr ⟨e,trivial,by simp [pathColor,linearColor,h]⟩
    · rintro (rfl|⟨e,_,rfl⟩)
      · exact ⟨f,trivial,by simp [pathColor,hf']⟩
      by_cases h : e = f
      · exact ⟨g,trivial,by simp [pathColor,hgf,hg',h,linearColor,hf']⟩
      exact ⟨e,trivial,by simp [pathColor,linearColor,h]⟩
  rw [List.length_cons,paletteSize,paletteSize,linearPalette hm hn hs] at he
  exact he

def lowCount (l : List Nat) := (l.filter (fun i => decide (i < 2))).length
def firstHit (S : VSet n) (p : WalkList n) :=
  match p with
  | [] => 0
  | x::_ => if S x then 1 else 0

theorem pathBudget (S : VSet n) (f : Edge n) (p : WalkList n) (hd : p.Nodup) :
    p.length + firstHit S p ≤
      2*hits S p + lowCount ((pathEdges p).map (pathColor S f)) + 1 := by
  induction p with
  | nil => simp [lowCount,pathEdges,hits,firstHit]
  | cons x t ih =>
    cases t with
    | nil => by_cases hx : S x <;> simp [hits,firstHit,hx,pathEdges,lowCount]
    | cons y t =>
      have hn : x ≠ y := by simp at hd;grind
      obtain ⟨e,he⟩ := pairExists hn
      have h := ih (List.nodup_cons.mp hd).2
      have hu : S x ∨ S y ∨ pathColor S f e < 2 := by
        have hv := pairVertices (e := e) (x := x) (y := y) (by simp [he])
        unfold pathColor meets
        grind
      have hhit : hits S (x::y::t) = hits S (y::t) + (if S x then 1 else 0) := by
        by_cases hx : S x <;> simp [hits,hx]
      rw [hhit,pathEdges,he,List.singleton_append,List.map_cons]
      have hlo (l : List Nat) : lowCount (pathColor S f e::l) =
          lowCount l + (if pathColor S f e < 2 then 1 else 0) := by
        by_cases he' : pathColor S f e < 2 <;> simp [lowCount,he']
      rw [hlo]
      simp only [firstHit,List.length_cons] at h ⊢
      grind

theorem pathConstruction (hm : 3 ≤ m) (hn : 2*m ≤ n) (hs : card S = m-2)
    {f : Edge n} (hf : endsIn (outside S) f) :
    UsesColors (pathColor S f) = L m n+1 ∧ avoids (pathColor S f) [2*m] := by
  refine ⟨pathPalette hm hn hs hf,?_⟩
  rintro ⟨ps,⟨hl,hd⟩,hr⟩
  obtain ⟨p,rfl,hp⟩ := List.map_eq_singleton_iff.mp hl
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil] at hr
  simp only [List.flatten_cons,List.flatten_nil,List.append_nil] at hd
  have h := pathBudget S f p hd
  have h' := hitsBound hd S
  have hlow : lowCount ((pathEdges p).map (pathColor S f)) ≤ 2 :=
    lenSubset (List.Nodup.sublist List.filter_sublist hr) (r := List.range 2)
      fun _ hi => List.mem_range.mpr (of_decide_eq_true (List.mem_filter.mp hi).2)
  omega

theorem pathLower (hm : 3 ≤ m) (hn : 2*m ≤ n) :
    max (C m) (L m n+1) ≤ antiRamsey n [2*m] := by
  apply Nat.max_le.mpr
  constructor
  · exact cliqueCLower (m := m) (by omega) hn (by simp) (by simp;omega)
  obtain ⟨S,hs⟩ := getSet (n := n) (m-2) (by omega)
  obtain ⟨f,hf⟩ := outsidePair (S := S) (by omega)
  obtain ⟨he,ha⟩ := pathConstruction hm hn hs hf
  exact he ▸ arWitness ha

-- Two configurations, lines 2024–2031.
def denseCore (G : Graph n) (m : Nat) :=
  ∃ S, card S = 2*m-2 ∧ missing G S ≤ 2*m-6

theorem incidentChoice (hs : card S + 2 ≤ n) (hi : 1 ≤ card S)
    (hq : chooseTwo (card S)+2 ≤ UsesColors c) :
    ∃ x y z i j, ¬ S x ∧ ¬ S y ∧ S z ∧ hostColor c x y i ∧ hostColor c y z j ∧ i ≠ j ∧
    (i ∉ colors c (induced (complete n) S) ∨ j ∉ colors c (induced (complete n) S)) := by sorry

theorem denseCorePath (hm : 3 ≤ m) (hn : 2*m ≤ n) (hr : rep c G)
    (hq : C m+1 ≤ UsesColors c) (hc : denseCore G m) : HasRainbowCopy c [2*m] := by sorry

theorem balancedCycle {t : Nat} (ht : 2 ≤ t) (ha : apart X Y)
    (hx : card X = t) (hy : card Y = t) (hd : t*t ≤ size (bipart G X Y) + (t-2)) :
    hasCycle (bipart G X Y) (unionV X Y) (2*t) := by sorry

theorem nearBipartitePath (hm : 3 ≤ m) (hr : rep c G)
    (hb : nearBipartite G (allV n) (m-1) (m+1) (m-3)) :
    HasRainbowCopy c [2*m] := by sorry

-- Internal graphs in a minimizing partition, lines 2034–2083.
structure PathPart (c : Coloring n) (m : Nat) (T : Parts n) (G : Graph n)
    (S : VSet n) (p : Nat) : Prop where
  trial : initialTrial c m
  internal : internalRep c T G
  few : crossCount c T + 2 ≤ T.length
  part : S ∈ T
  path : hasPath G S p
  longest : ∀ B ∈ T, ∀ Q, pathOn G B Q → Q.length ≤ p

variable {T : Parts n} {p : Nat}

theorem pathPartRange (hp : PathPart c m T G S p) :
    m ≤ p ∧ p ≤ 2*m-2 ∧
    ∀ B ∈ T, B ≠ S → ∀ Q, pathOn G B Q → Q.length ≤ 2*m-1-p := by sorry

theorem fullPathPart (hp : PathPart c m T G S p) (he : p = 2*m-2) :
    (card S = p → denseCore G m) ∧
    (p < card S → UsesColors c ≤ max (C m) (L m n)) := by sorry

def star (G : Graph n) (S : VSet n) :=
  ∃ v, S v ∧ (∀ x, S x → x ≠ v → adj G x v) ∧ independent G (without S v)

theorem longestThreeStar (hg : connected G S) (hs : 3 < card S)
    (hp : hasPath G S 3) (hn : ¬ hasPath G S 4) :
    star G S ∧ countIn G S = card S-1 := by sorry

theorem shorterPathPart (hp : PathPart c m T G S p) (hm : m ≤ p) (hl : p < 2*m-2) :
    2*(countIn G (outside S) + crossCount c T + 1) ≤ (2*m-2-p+1)*(n-card S) ∧
    UsesColors c ≤ max (C m) (L m n) := by sorry

theorem sizeMono {H : Graph n} (hs : subgraph G H) : size G ≤ size H :=
  lenSubset (edgeListNodup G) (r := edges H) fun e he => (memEdges e).mpr (hs e ((memEdges e).mp he))

theorem pathConnected (ht : initialTrial c m) : connectedRep c := by
  apply Classical.byContradiction
  intro h
  have ⟨⟨hm,hn,hq,hf⟩,_⟩ := ht
  obtain ⟨T,R,hr,_,hc,_⟩ := badPartition (by omega) h
  have hex : ∃ k S, S ∈ T ∧ hasPath R S k := by
    obtain ⟨S,hs,hx⟩ := hr.1.2.2.1 ⟨0,by omega⟩
    exact ⟨1,S,hs,[_],pathSingleton R hx,rfl⟩
  obtain ⟨p,⟨S,hs,hp⟩,hmax⟩ := attain (fun k => ∃ S, S ∈ T ∧ hasPath R S k) n hex (by
    rintro _ ⟨_,_,q,hq,rfl⟩;rw [← cardList hq.2.1];exact cardLe _)
  have hpart : PathPart c m T R S p :=
    ⟨ht,hr,hc,hs,hp,fun B hB q hq => hmax _ ⟨B,hB,q,hq,rfl⟩⟩
  obtain ⟨hl,hu,_⟩ := pathPartRange hpart
  unfold pathColors at hq
  by_cases he : p = 2*m-2
  · obtain ⟨h1,h2⟩ := fullPathPart hpart he
    have hle : p ≤ card S := by
      obtain ⟨q,hq,rfl⟩ := hp
      rw [← cardList hq.2.1];exact cardMono hq.2.2.1
    by_cases ha : card S = p
    · obtain ⟨X,hX,hd⟩ := h1 ha
      obtain ⟨H,hH,hsub⟩ := extendRainbow hr.2.1
      have h' : countIn R X ≤ countIn H X :=
        sizeMono fun e h => ⟨hsub e h.1,h.2⟩
      apply hf
      apply denseCorePath hm hn hH (by omega)
      exact ⟨X,hX,by unfold missing at *;omega⟩
    have := h2 (by omega)
    omega
  have := (shorterPathPart hpart hl (by omega)).2
  omega

-- Exceptional case m = 3, n = 6, line 2087.
def pathMaximal (G : Graph n) :=
  ¬ hasPath G (allV n) n ∧
    ∀ e, ¬ G e → hasPath (fun f => G f ∨ f = e) (allV n) n

theorem sixClosure {R H : Graph 6} (hc : connected R (allV 6)) (he : size R = 8)
    (hr : subgraph R H) (hh : pathMaximal H) :
    denseCore R 3 ∨ ∃ B, card B = 4 ∧ (∀ v, B v → deg R v ≤ 2) ∧ countIn R B ≤ 1 := by sorry

theorem sixLowFour {d : Coloring 6} {R : Graph 6} (hr : rep d R) (he : size R = 8)
    {B : VSet 6} (hb : card B = 4) (hl : ∀ v, B v → deg R v ≤ 2) (hi : countIn R B ≤ 1) :
    HasRainbowCopy d [6] := by sorry

theorem pathSix : antiRamsey 6 [6] ≤ 7 := by
  apply (threshold _ _ _).mpr
  intro d h
  apply Classical.byContradiction
  intro hn
  have ht : initialTrial d 3 := ⟨⟨by decide,by decide,h,hn⟩,by decide⟩
  obtain ⟨R,hr,hc⟩ := pathConnected ht
  have he : size R = 8 := (repSize hr).trans h
  have hp : ¬ hasPath R (allV 6) 6 := fun h => hn (repCopy hr (copyPath h))
  obtain ⟨q,⟨H,hs,hf,rfl⟩,hmax⟩ := attain
    (fun k => ∃ H, subgraph R H ∧ ¬ hasPath H (allV 6) 6 ∧ size H = k)
    (size (complete 6)) ⟨_,R,fun _ h => h,hp,rfl⟩ (by
      rintro _ ⟨H,_,_,rfl⟩;exact sizeMono (fun _ _ => trivial))
  have hh : pathMaximal H := by
    refine ⟨hf,?_⟩
    intro e hne
    apply Classical.byContradiction
    intro hneg
    let J : Graph 6 := fun f => H f ∨ f = e
    have hle := hmax _ ⟨J,fun f hf => Or.inl (hs f hf),hneg,rfl⟩
    have hlt : size H < size J := by
      apply lenSubset (List.nodup_cons.mpr ⟨fun h => hne ((memEdges e).mp h),edgeListNodup H⟩)
        (r := edges J)
      intro f h
      exact (memEdges f).mpr ((List.mem_cons.mp h).elim Or.inr (fun g => Or.inl ((memEdges f).mp g)))
    omega
  rcases sixClosure hc he hs hh with hd|⟨B,hb,hl,hi⟩
  · exact hn (denseCorePath (m := 3) (by decide) (by decide) hr (by rw [h];decide) hd)
  exact hn (sixLowFour hr he hb hl hi)

-- Stability and equality, lines 2090–2133.
def leaves (G : Graph n) (S : VSet n) : VSet n := fun v => S v ∧ degreeIn G S v = 1

theorem coneBound (hg : connected G (allV n)) (hn : 2*m ≤ n) (hm : 4 ≤ m)
    (hp : ¬ hasPath G (allV n) (2*m)) :
    twoConnected (cone G) (allV (n+1)) ∧ circBelow (cone G) (allV (n+1)) (2*m+1) ∧
      size (cone G) = size G+n := by sorry

theorem coneBipartite (hm : 4 ≤ m) (hr : rep c G)
    (hb : nearBipartite (cone G) (allV (n+1)) m (m+1) (m-3)) :
    HasRainbowCopy c [2*m] := by sorry

theorem strictStability (ht : initialTrial c m) (hm : 4 ≤ m) (hr : rep c G)
    (hg : connected G (allV n)) (hs : stability (n+1) (2*m+1) < size (cone G)) :
    nearBipartite (cone G) (allV (n+1)) m (m+1) (m-3) ∨
    (n-2*m+2 ≤ card (leaves G (allV n)) ∧ denseCore G m) := by sorry

theorem onlyEquality (ht : initialTrial c m) (hm : 4 ≤ m) :
    equalityTrial c m ∧ 2*m < n ∧ UsesColors c+n = stability (n+1) (2*m+1) := by sorry

def thinEdge (G : Graph n) (m : Nat) (x y : Fin n) := adj G x y ∧ common G x y ≤ m-4

theorem afterContraction (ht : equalityTrial c m) (hr : rep c G) (hg : connected G (allV n))
    (he : thinEdge G m x y) :
    let H := contract G x y
    let B := without (allV n) y
    connected H B ∧ ¬ hasPath H B (2*m) ∧ L m (n-1)+2 < countIn H B ∧
    stability n (2*m+1) < countIn H B + (n-1) := by sorry

theorem contractionLeaves (ht : equalityTrial c m) (hr : rep c G) (hg : connected G (allV n))
    (he : thinEdge G m x y) :
    n-2*m+1 ≤ card (leaves (contract G x y) (without (allV n) y)) ∧
    ∃ v, deg G v ≤ 2 ∧ (m = 4 → deg G v ≤ 1) := by sorry

theorem secondContraction (ht : equalityTrial c m) (hr : rep c G) (hg : connected G (allV n))
    (hl : deg G x ≤ 2) (h4 : m = 4 → deg G x ≤ 1) :
    ∃ v, thinEdge G m v x ∧ ∃ S, ¬ S x ∧ card S = 2*m-2 ∧
      missing (contract G v x) S ≤ n-2*m+1 ∧ missing G S ≤ 2*m-6 := by sorry

theorem triangleLower (ht : equalityTrial c m) (hr : rep c G) (hg : connected G (allV n))
    (he : adj G x y) : m-3 ≤ common G x y := by
  apply Classical.byContradiction
  intro h
  have hm := ht.2.1
  obtain ⟨_,v,hv,h4⟩ := contractionLeaves ht hr hg (x := x) (y := y) ⟨he,by omega⟩
  obtain ⟨_,_,S,_,hs,_,hd⟩ := secondContraction ht hr hg hv h4
  have hq := ht.1.1.2.2.1
  unfold pathColors at hq
  exact ht.1.1.2.2.2 (denseCorePath (by omega) ht.1.1.2.1 hr (by omega) ⟨S,hs,hd⟩)

theorem trianglesNoBridge (hs : ∀ i j, adj G i j → 0 < common G i j) :
    ∀ f, ¬ bridge G f := by
  rintro f ⟨hf,hn⟩
  obtain ⟨z,⟨e,he,hg⟩,hz⟩ := cardPos (S := fun z => adj G f.val.1 z ∧ adj G f.val.2 z)
    (hs _ _ (edgeAdj hf))
  have h1 := adjNe (show adj G f.val.1 z from ⟨e,he,hg⟩)
  have h2 := adjNe hz
  have h3 := adjNe (edgeAdj hf)
  have hne : ¬ incident f z := by unfold incident;grind
  obtain ⟨d,hd,hd'⟩ := adjSym hz
  let H : Graph n := fun g => G g ∧ g ≠ f
  have hp := pathPrepend (pathSingleton H (S := allV n) (x := f.val.2) trivial) rfl
    (y := z) ⟨d,hd,hd',fun eq => hne (eq ▸ (pairEnds hd).1)⟩ trivial (by simp;grind)
  exact hn ⟨_,pathPrepend hp rfl (y := f.val.1)
    ⟨e,he,hg,fun eq => hne (eq ▸ (pairEnds he).2.1)⟩ trivial (by simp [h1,h3]),rfl,rfl⟩

theorem allCommon (ht : equalityTrial c m) (hr : rep c G) (hg : connected G (allV n))
    (hne : x ≠ y) : m-3 ≤ common G x y := by
  obtain ⟨e,he⟩ := pairExists hne
  have hm := ht.2.1
  have hn := trianglesNoBridge (G := G) (fun i j h => by
    have := triangleLower ht hr hg h;omega)
  obtain ⟨S,hs,hx⟩ := componentAt (swapIn c G e) (S := allV n) (x := x) trivial
  have hu := propagate hg (show allV n x from trivial) hx (fun _ _ hi _ _ => closedSwap hr hs hn hi)
  have hS : S = allV n := funext fun i => propext ⟨hs.1 i,hu i⟩
  rw [hS] at hs
  have ha : adj (swapIn c G e) x y := ⟨e,by simp [he],Or.inl rfl⟩
  apply Nat.le_trans (triangleLower ht (exchange hr e) hs.2.1 ha)
  apply cardMono
  intro z h
  have hn1 := adjNe h.1
  have hn2 := adjNe h.2
  have hne' : ¬ incident e z := fun hz => by
    have := (pairEnds (x := x) (y := y) (e := e) (by simp [he])).2.2 _ hz
    grind
  have aux (i : Fin n) : adj (swapIn c G e) i z → adj G i z := by
    rintro ⟨f,hf,rfl|⟨hf',_⟩⟩
    · exact False.elim (hne' (pairEnds hf).2.1)
    exact ⟨f,hf,hf'⟩
  exact ⟨aux x h.1,aux y h.2⟩

end
end EvenForest
