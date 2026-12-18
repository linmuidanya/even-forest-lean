import EvenForest.FKSS.Core

/-! Excluding short augmenting paths, including after one color exchange. -/

namespace EvenForest.FKSS
open Classical
noncomputable section
variable {n : Nat}
variable {M S T P Q : List (Pair n)} {i j k : Pair n} {x y u v : Fin n}
    {U : VSet n} {G : Rel n} {c : Coloring n} {a b : Bool}

def full (G : Rel n) (i j : Pair n) := ∀ a b, G (tip i a) (tip j b)

def sees (G : Rel n) (i : Pair n) (x : Fin n) := ∃ b, G (tip i b) x

def reaches (G : Rel n) (U : VSet n) (i : Pair n) := ∃ x, U x ∧ sees G i x

def tied (G : Rel n) (i j : Pair n) := ∃ a b, G (tip i a) (tip j b)

namespace NoAugment
variable (B : NoAugment M U G)
include B

theorem diff (hi : i ∈ M) (hj : j ∈ M) (hij : i ≠ j) (a b : Bool) :
    tip i a ≠ tip j b := fun h => hij (uniqueTip B.nd hi hj h).1

theorem opp (hi : i ∈ M) (a : Bool) : tip i a ≠ tip i (!a) := by
  intro h
  have := (uniqueTip B.nd hi hi h).2
  cases a <;> contradiction

theorem apartTip (hi : i ∈ M) (hx : U x) (a : Bool) :
    tip i a ≠ x := fun h => B.sep i hi a (h.symm ▸ hx)

theorem zero (hx : U x) (hy : U y) (hne : x ≠ y) : ¬ G x y := by
  intro h
  exact B.stop [] [(x,y)] (by simp) rfl (by simp [supp, ends, hne])
    (by simp [supp, ends, hx, hy]) (by simp [h])

theorem one (hi : i ∈ M) (hx : U x) (hy : U y) (hne : x ≠ y)
    (h1 : G (tip i a) x) (h2 : G (tip i (!a)) y) : False := by
  have h := B.apartTip hi hx
  have h' := B.apartTip hi hy
  have ho := B.opp hi a
  refine B.stop [i] [(tip i a,x),(tip i (!a),y)] (by simp [hi]) rfl ?_ ?_ ?_
  · simp [supp, ends]; grind
  · simp only [supp, List.flatMap_cons, ends, List.flatMap_nil, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false]
    cases a <;> simp [tip, hx, hy]
  · simp [h1,h2]

theorem two (hi : i ∈ M) (hj : j ∈ M) (hij : i ≠ j) (hx : U x) (hy : U y) (hne : x ≠ y)
    (h1 : sees G i x) (h2 : sees G j y) (h : full G i j) : False := by
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  have xa := B.apartTip hi hx
  have xb := B.apartTip hj hx
  have ya := B.apartTip hi hy
  have yb := B.apartTip hj hy
  have da := B.opp hi a
  have db := B.opp hj b
  have ab := B.diff hi hj hij
  refine B.stop [i,j] [(tip i a,x),(tip j b,y),(tip i (!a),tip j (!b))]
    (by simp [hi,hj]) rfl ?_ ?_ ?_
  · simp [supp, ends]; grind
  · simp [supp, ends, hx, hy, tip]; grind
  · simp [ha,hb,h _ _]

theorem three (hi : i ∈ M) (hj : j ∈ M) (hk : k ∈ M)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hx : U x) (hy : U y) (hne : x ≠ y)
    (h1 : sees G i x) (h2 : sees G j y) (h : full G i k) (h' : full G j k) : False := by
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  have xa := B.apartTip hi hx
  have xb := B.apartTip hj hx
  have xc := B.apartTip hk hx
  have ya := B.apartTip hi hy
  have yb := B.apartTip hj hy
  have yc := B.apartTip hk hy
  have da := B.opp hi a
  have db := B.opp hj b
  have dc : tip k true ≠ tip k false := B.opp hk true
  have ab := B.diff hi hj hij
  have ac := B.diff hi hk hik
  have bc := B.diff hj hk hjk
  refine B.stop [i,j,k] [(tip i a,x),(tip j b,y),(tip i (!a),tip k true),
    (tip j (!b),tip k false)] (by simp [hi,hj,hk]) rfl ?_ ?_ ?_
  · simp [supp, ends]; grind
  · simp [supp, ends, hx, hy, tip]; grind
  · simp [ha,hb,h _ _,h' _ _]

end NoAugment

end
end EvenForest.FKSS
