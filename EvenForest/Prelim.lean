import EvenForest.Lower
import EvenForest.FKSS.Bound

namespace EvenForest
open Classical
noncomputable section
variable {n m : Nat}

variable {F H : List Nat} {a b : Nat} {c : Coloring n} {G : Graph n}

-- External matching inputs CLT, FKSS, HY. Equations (1.1), (1.2).
theorem matchingSpanning (hm : 3 ≤ m) :
    antiRamsey (2*m) (matching m) = max (K m+1) (L m (2*m)) := by sorry

-- Internal elementary cases and conversion to the original API.
def oppositePairs : Coloring 4 := fun e =>
  if e.val.1.val + e.val.2.val = 3 then 0
  else if (e.val.1.val + e.val.2.val)%2 = 0 then 1 else 2


theorem twoEdgesAvoidance (d : Coloring n) :
    avoids d (matching 2) ↔ ∀ e f, apart (incident e) (incident f) → d e = d f := by
  constructor
  · intro h e f ha
    apply Classical.byContradiction
    intro hc
    apply h
    have ex : e.val.1 ≠ e.val.2 := by have := e.property; omega
    have fx : f.val.1 ≠ f.val.2 := by have := f.property; omega
    refine ⟨[[e.val.1,e.val.2],[f.val.1,f.val.2]],⟨rfl,?_⟩,?_⟩
    · simp [List.nodup_cons]
      unfold apart incident at ha
      grind
    have hedge (a : Edge n) : pathEdges [a.val.1,a.val.2] = [a] := by
      simp [pathEdges,edgeBetween,a.property]
    simp [hedge,hc]
  · rintro h ⟨ps,⟨hl,hd⟩,hr⟩
    change ps.map List.length = [2,2] at hl
    obtain ⟨p,ts,rfl,hp,ht⟩ := List.map_eq_cons_iff.mp hl
    obtain ⟨q,rfl,hq⟩ := List.map_eq_singleton_iff.mp ht
    have two {p : WalkList n} (hp : p.length = 2) : ∃ x y, p = [x,y] := by
      match p with
      | [] | [_] | _::_::_::_ => simp at hp
      | [x,y] => exact ⟨x,y,rfl⟩
    obtain ⟨x,y,rfl⟩ := two hp
    obtain ⟨u,v,rfl⟩ := two hq
    simp at hd
    obtain ⟨e,he⟩ := pairExists (x := x) (y := y) (by grind)
    obtain ⟨f,hf⟩ := pairExists (x := u) (y := v) (by grind)
    have h1 := (pairEnds (e := e) (x := x) (y := y) (by simp [he])).2.2
    have h2 := (pairEnds (e := f) (x := u) (y := v) (by simp [hf])).2.2
    have heq := h e f (by intro z hz hz'; have := h1 z hz;have := h2 z hz';grind)
    simp [pathEdges,he,hf,heq] at hr

theorem oppositePairConstruction : UsesColors oppositePairs = 3 ∧ avoids oppositePairs (matching 2) := by
  constructor
  · decide
  rw [twoEdgesAvoidance]
  intro e f ha
  have h1 := e.property
  have h2 := f.property
  have hx := ha _ (Or.inl rfl)
  have hy := ha _ (Or.inr rfl)
  unfold incident at hx hy
  unfold oppositePairs
  repeat' split
  all_goals omega

theorem twoEdgesFour : antiRamsey 4 (matching 2) = 3 := by
  apply Nat.le_antisymm
  · apply arBound.mpr
    intro d h
    have ha := (twoEdgesAvoidance d).mp h
    let a : Edge 4 := ⟨(0,1),by decide⟩
    let b : Edge 4 := ⟨(0,2),by decide⟩
    let f : Edge 4 := ⟨(0,3),by decide⟩
    have classify : ∀ e ∈ completeEdges 4,
        e = a ∨ e = b ∨ e = f ∨ apart (incident e) (incident a) ∨
          apart (incident e) (incident b) ∨ apart (incident e) (incident f) := by
      unfold apart incident
      decide
    have hb := lenSubset (distinctErase ((completeEdges 4).map d))
      (r := [d a,d b,d f]) fun i hi => by
        obtain ⟨e,he,rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hi)
        have := classify e he
        simp only [List.mem_cons,List.not_mem_nil]
        grind
    exact hb
  · obtain ⟨he,h⟩ := oppositePairConstruction
    exact he ▸ arWitness h

theorem twoEdgesLarger (hn : 5 ≤ n) : antiRamsey n (matching 2) = 1 := by
  apply Nat.le_antisymm
  · apply arBound.mpr
    intro d hd
    have ha := (twoEdgesAvoidance d).mp hd
    have eq (e f : Edge n) : d e = d f := by
      by_cases h : apart (incident e) (incident f)
      · exact ha e f h
      unfold apart at h
      obtain ⟨v,hv⟩ := Classical.not_forall.mp h
      have hve : incident e v := by grind
      have hvf : incident f v := by grind
      let p := [v,other v e,other v f]
      have hp : card (verts p) ≤ 3 :=
        lenSubset (distinctVertices (verts p)) (r := p) fun _ hx => vertexMem.mp hx
      obtain ⟨g,hg⟩ := outsidePair (S := verts p) (by omega)
      have aux (j : Edge n) (hj : incident j v) (hk : other v j ∈ p) :
          apart (incident j) (incident g) := by
        have h' := (pairEnds (e := j) (x := v) (y := other v j)
          (by simp [recover hj])).2.2
        intro x hx hx'
        have hxp : x ∈ p := by rcases h' x hx with rfl|rfl; simp [p];exact hk
        rcases hx' with rfl|rfl
        · exact hg.1 hxp
        exact hg.2 hxp
      exact (ha e g (aux e hve (by simp [p]))).trans (ha f g (aux f hvf (by simp [p]))).symm
    let a : Edge n := ⟨(⟨0,by omega⟩,⟨1,by omega⟩),by simp⟩
    exact lenSubset (distinctErase ((completeEdges n).map d)) (r := [d a]) fun i hi => by
      obtain ⟨e,_,rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hi)
      exact List.mem_singleton.mpr (eq e a)
  · have h := cliqueKLower (n := n) (m := 2) (F := [2,2]) (by decide) (by omega) rfl
      (by simp)
    exact h

/-- FKSS, Theorem 1.1, with one subtracted from the forcing threshold. -/
theorem matchingNonspanning (hm : 3 ≤ m) (hn : 2*m < n) :
    antiRamsey n (matching m) = max (K m) (L m n) :=
  FKSS.formula hm hn (twoEdgesLarger (by omega))

def pairStart (m : Nat) := (5*m-1)/2
def baseDegree (m : Nat) := if m%2 = 1 then m-2 else m/2-1

theorem linearIdentity (hm : 2 ≤ m) (hn : 2*m ≤ n) :
    L m n + chooseTwo (m-1) = (m-2)*n+1 := by
  have h : chooseTwo (m-1) ≤ (m-2)*n := by
    unfold chooseTwo
    rw [Nat.mul_comm,Nat.sub_sub,show 1+1=2 by rfl]
    have := Nat.mul_le_mul_left (m-2) (show m-1 ≤ n by omega)
    omega
  unfold L
  omega

theorem differenceK (hm : 2 ≤ m) (hn : 2*m ≤ n) :
    2*L m n + (m-2)*(5*m-7) = 2*K m + (m-2)*(2*n) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hm
  have hl := linearIdentity hm hn
  unfold K
  rw [show 2*(2+t)-3=2*t+1 by omega]
  rw [show 2+t-1=t+1 by omega,show 2+t-2=t by omega] at hl
  rw [show 2+t-2=t by omega,show 5*(2+t)-7=5*t+3 by omega]
  have h1 := twiceChoose (2*t+1)
  have h2 := twiceChoose (t+1)
  grind

theorem differenceC (hm : 2 ≤ m) (hn : 2*m ≤ n) :
    2*L m n + (m-2)*(5*m-3) + 2 = 2*C m + (m-2)*(2*n) := by
  have h := differenceK hm hn
  unfold C
  rw [show 2*m-2 = 2*m-3+1 by omega,nextChoose]
  rw [show 5*m-3 = 5*m-7+4 by omega,Nat.mul_add]
  unfold K at h
  omega

theorem crossover (hm : 4 ≤ m) (hn : 2*m ≤ n) :
    (C m ≤ L m n ↔ pairStart m ≤ n) := by
  have h := differenceC (by omega) hn
  unfold pairStart
  constructor
  · intro hle
    apply Nat.le_of_not_gt
    intro hgt
    have := Nat.mul_le_mul_left (m-2) (show 2*n ≤ 5*m-3 by omega)
    omega
  intro hge
  have h' := Nat.mul_le_mul_left (m-2) (show (5*m-3)+1 ≤ 2*n by omega)
  rw [Nat.mul_succ] at h'
  omega

theorem baseGap (hm : 4 ≤ m) :
    2*m < pairStart m ∧ L m (pairStart m)+1 = C m + baseDegree m ∧
    (C m < L m (pairStart m) ↔ 5 ≤ m) := by
  have hn : 2*m < pairStart m := by unfold pairStart; omega
  have h := differenceC (m := m) (n := pairStart m) (by omega) (by omega)
  refine ⟨hn,?_⟩
  unfold baseDegree
  split
  · rw [show 2*pairStart m = (5*m-3)+2 by unfold pairStart;omega,Nat.mul_add] at h
    omega
  rw [show 2*pairStart m = (5*m-3)+1 by unfold pairStart;omega,Nat.mul_succ] at h
  omega

theorem linearStep (hm : 3 ≤ m) (hn : 2*m < n) : L m n = L m (n-1) + (m-2) := by
  have h := linearIdentity (m := m) (n := n) (by omega) (by omega)
  have h' := linearIdentity (m := m) (n := n-1) (by omega) (by omega)
  rw [Nat.mul_sub,Nat.mul_one] at h'
  have := Nat.mul_le_mul_left (m-2) (show 1 ≤ n by omega)
  omega

theorem matchingBranches (hm : 3 ≤ m) :
    (max (K m+1) (L m (2*m)) = if m ≤ 6 then L m (2*m) else K m+1) := by
  split
  · have h : m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 := by omega
    rcases h with rfl|rfl|rfl|rfl <;> decide
  have h := differenceK (m := m) (n := 2*m) (by omega) (by omega)
  have := Nat.mul_le_mul_left (m-2) (show 2*(2*m) ≤ 5*m-7 by omega)
  omega

theorem antiRamsey_matching (n m : Nat) (hm : 2 ≤ m) (hn : 2*m ≤ n) :
    antiRamsey n (List.replicate m 2) = matchingValue n m := by
  change antiRamsey n (matching m) = _
  by_cases h : m = 2
  · subst m
    by_cases he : n = 4
    · subst n; exact twoEdgesFour
    simpa [matchingValue,he] using twoEdgesLarger (n := n) (by omega)
  have hm' : 3 ≤ m := by omega
  by_cases he : n = 2*m
  · subst n
    rw [matchingSpanning hm',matchingBranches hm']
    simp [matchingValue,h]
  rw [matchingNonspanning hm' (by omega)]
  simp [matchingValue,h,he]

-- External FGLX, Theorem 10 as used at m = 4.
theorem fangTwoFours (hn : 8 ≤ n) :
    antiRamsey n [4,4] = max (C 4) (L 4 n) := by sorry
end
end EvenForest
