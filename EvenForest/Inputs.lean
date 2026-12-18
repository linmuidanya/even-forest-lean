import EvenForest.Prelim

namespace EvenForest

open Classical
noncomputable section
variable {n m : Nat}

/- External inputs in the forms used by §§3–4 and Appendix A.
   All statements here are admitted, including the cited ones. -/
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
theorem egPath {P : WalkList n} (hl : longest G S P) :
    2*countIn G S + card S ≤ P.length * card S := by sorry

theorem egCycle {P : WalkList n} (hl : longestCycle G S P) :
    2*countIn G S ≤ P.length * (card S-1) := by sorry

theorem connectedPathBound (hc : connected G S) (hp : 4 ≤ p) (hb : p+1 ≤ card S)
    (hno : ¬ hasPath G S (p+1)) :
    countIn G S ≤ max (h (card S) p 1) (h (card S) p ((p-1)/2)) := by sorry

theorem ore (hs : 3 ≤ card S)
    (hd : ∀ x y, S x → S y → x ≠ y → ¬ adj G x y →
      card S ≤ degreeIn G S x + degreeIn G S y) : hasCycle G S (card S) := by sorry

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

theorem badPartition (hn : 2 ≤ n) (hc : ¬ connectedRep c) :
    ∃ P R, internalRep c P R ∧ 2 ≤ P.length ∧ crossCount c P + 2 ≤ P.length ∧
      size R + crossCount c P = UsesColors c := by sorry

end
end EvenForest
