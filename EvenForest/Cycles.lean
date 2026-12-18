import EvenForest.Appendix

namespace EvenForest

open Classical
noncomputable section
variable {n m : Nat}

/- §3.1. Normalize a ≤ b after the interchange in line 1092. -/
variable {a b : Nat} {c : Coloring n} {G : Graph n} {P : WalkList n}

def critical (c : Coloring n) (a b m : Nat) :=
  2 ≤ a ∧ a ≤ b ∧ a+b = m ∧ 5 ≤ m ∧ n = pairStart m ∧
  UsesColors c = L m n + 1 ∧ avoids c (pair a b)
def rim (G : Graph n) (P : WalkList n) (m : Nat) :=
  cycleOn G (allV n) P ∧ P.length = 2*m-2
def attached (G : Graph n) (P : WalkList n) :=
  ∀ x, x ∉ P → ∃ y ∈ P, adj G x y
def attachedRep (c : Coloring n) (m : Nat) :=
  ∃ G P, rep c G ∧ rim G P m ∧ attached G P

-- (1.3) and (3.1), then lines 957–1029. This uses only the pre-critical range.
theorem initialBounds {F : List Nat} (hf : IsEvenLinearForest F) (hs : F.sum = 2*m)
    (hn : 2*m ≤ n) (h2 : 2 ∉ F) :
    max (C m) (L m n) ≤ antiRamsey n F ∧ antiRamsey n F ≤ max (C m) (L m n+1) := by sorry

theorem pairClique (ha : 2 ≤ a) (hb : 2 ≤ b) (hs : a+b = m) (hn : 2*m ≤ n)
    (hl : n < pairStart m) : antiRamsey n (pair a b) = C m := by sorry

theorem criticalDegree (hc : critical c a b m) :
    antiRamsey (n-1) (pair a b) = C m ∧ (∀ v, baseDegree m ≤ lose c v) ∧
    everyMin c (baseDegree m) ∧ ∀ G, rep c G → ¬ hasPath G (allV n) (2*m) := by sorry

-- Lines 1092–1132.
theorem unattachedComponent (hp : rim G P m) (hf : ¬ hasPath G (allV n) (2*m))
    {x : Fin n} (hx : x ∉ P) (hno : ¬ ∃ y ∈ P, adj G x y) :
    ∃ B, component G (allV n) B ∧ B x ∧ apart B (verts P) ∧ minDeg G + 1 ≤ card B := by sorry

theorem noConsecutive (hc : critical c a b m) (hr : rep c G)
    (hp : rim G P m) (ha : attached G P) :
    ∀ x, x ∉ P → ∀ e, cycleGraph P e → ¬ (adj G x e.val.1 ∧ adj G x e.val.2) := by sorry

theorem outsideColors (hc : critical c a b m) (hr : rep c G) (hp : rim G P m)
    (ha : attached G P) (hd : baseDegree m ≤ minDeg G) :
    independent G (outside (verts P)) ∧
    ∀ e, endsIn (outside (verts P)) e → c e ∈ colors c (cycleGraph P) := by sorry

-- Cyclic numbering here starts at 0, unlike the path numbering.
def markedRim (c : Coloring n) (P : WalkList n) (x y : Fin n) :=
  x ∉ P ∧ y ∉ P ∧ x ≠ y ∧ ∃ u v i, P[0]? = some u ∧ P[1]? = some v ∧
    hostColor c x y i ∧ hostColor c u v i

theorem forbiddenAttachments (hc : critical c a b m) (hr : rep c G) (hp : rim G P m)
    {x y : Fin n} (hxy : markedRim c P x y) :
    ∀ i ∈ [0,1,2*a-2,2*a+1], ∀ v, P[i]? = some v → ¬ adj G x v := by sorry

-- Lemma 3.2, lem-cycle-attachments. Last clause quantifies over K_n.
theorem cycleSplitting (hc : critical c a b m) (hr : rep c G)
    (hp : rim G P m) (ha : attached G P) :
    independent G (outside (verts P)) ∧ (∀ x, x ∉ P → deg G x ≤ m-3) ∧
    ∀ e, endsIn (outside (verts P)) e → c e ∈ colors c (cycleGraph P) := by sorry

-- Odd m ≥ 11. Lines 1164–1189.
theorem oddBlockCount (hc : critical c a b m) (ho : m%2 = 1) (hm : 11 ≤ m)
    (hr : rep c G) (hd : m-2 ≤ minDeg G) (hcut : ¬ twoConnected G (allV n)) :
    (∀ B, isBlock G B → card B ≤ n-m+2) ∧
    size G ≤ chooseTwo (n-m+2) + chooseTwo (m-1) := by sorry

theorem largeOddTwoConnected (hc : critical c a b m) (ho : m%2 = 1) (hm : 11 ≤ m)
    (hr : rep c G) : twoConnected G (allV n) := by sorry

theorem criticalRim (hc : critical c a b m) (hr : rep c G) (ht : twoConnected G (allV n))
    (hm : (m%2 = 1 ∧ 11 ≤ m) ∨ (m%2 = 0 ∧ 8 ≤ m)) :
    ∃ P, rim G P m ∧ attached G P := by sorry

theorem oddObstruction (hc : critical c a b m) (ho : m%2 = 1) :
    ¬ attachedRep c m := by sorry

-- Exceptional orders, lines 1191–1216 and 1342–1377.
theorem cycleSmallValues :
    cycleAR 11 8 = 28 ∧ cycleAR 14 10 = 47 ∧ cycleAR 17 12 = 71 ∧ cycleAR 22 16 = 127 := by sorry

theorem oddSevenNine (hc : critical c a b m) (hm : m = 7 ∨ m = 9) :
    attachedRep c m := by sorry

theorem fiveDeletion (hc : critical c a b 5) (hl : ∃ v, 29 ≤ UsesColors c - lose c v) :
    attachedRep c 5 ∨ HasRainbowCopy c [4,6] := by sorry

theorem fiveMin (hc : critical c a b 5) (hl : ∀ v, UsesColors c - lose c v ≤ 28) :
    everyMin c 4 := by sorry

-- Even m ≥ 8. Lines 1228–1293.
def disappears (c : Coloring n) (i : Nat) (v : Fin n) :=
  i ∈ colors c (complete n) ∧ ∀ e, c e = i → incident e v

theorem uniqueDisappearance {i : Nat} {x y : Fin n} (hne : x ≠ y)
    (hx : disappears c i x) (hy : disappears c i y) :
    ∀ e, c e = i → e ∈ edgeBetween x y := by sorry

def smallParts (P : Parts n) (m : Nat) :=
  (P.filter fun S => decide (card S ≤ m/2-1)).length

theorem disappearingIncidences (hc : critical c a b m) (he : m%2 = 0) (hm : 8 ≤ m)
    {T : Parts n} (ht : partition T) (hb : crossCount c T + 2 ≤ T.length) :
    (m/2-1)*smallParts T m ≤ 2*(T.length-2) ∧ smallParts T m + 3 ≤ T.length := by sorry

theorem threeGroupsBound (hc : critical c a b m) (he : m%2 = 0) (hm : 8 ≤ m)
    {T : Parts n} (ht : partition T) (hb : crossCount c T + 2 ≤ T.length)
    (hl : smallParts T m + 3 ≤ T.length) :
    UsesColors c ≤ chooseTwo (3*m/2-1) + 2*chooseTwo (m/2) + n-2 := by sorry

theorem evenConnected (hc : critical c a b m) (he : m%2 = 0) (hm : 8 ≤ m) :
    connectedRep c := by sorry

theorem evenCut (hc : critical c a b m) (he : m%2 = 0) (hm : 8 ≤ m)
    (hr : rep c G) (hg : connected G (allV n)) (hcut : ¬ twoConnected G (allV n)) :
    circBelow G (allV n) (3*m/2+1) ∧ size G ≤ chooseTwo (3*m/2) + chooseTwo m := by sorry

theorem evenLargeRim (hc : critical c a b m) (he : m%2 = 0) (hm : 8 ≤ m) :
    attachedRep c m := by sorry

-- Lemma 3.3, lines 1295–1340. S retains all cycle vertices.
def switchPair (G : Graph n) (P : WalkList n) (i : Nat) :=
  2 ≤ i ∧ i+2 ≤ P.length ∧ ∃ u v w z, P[0]? = some u ∧ P[1]? = some v ∧
    P[i]? = some w ∧ P[i+1]? = some z ∧ adj G u w ∧ adj G v z

theorem trimmedStability (hc : critical c a b m) (he : m%2 = 0) (hm : 6 ≤ m)
    (hr : rep c G) (hp : rim G P m) (ha : attached G P)
    {x : Fin n} (hx : x ∉ P) (hd : 3 ≤ deg G x) :
    ∃ S, inside (verts P) S ∧ S x ∧ card S = n-2 ∧ twoConnected G S ∧
      stability (card S) (2*m-1) < countIn G S ∧ inH G S (2*m-1) (m-1) := by sorry

theorem alternatingBound (hc : critical c a b m) (he : m%2 = 0) (hm : 6 ≤ m)
    (hr : rep c G) (hp : rim G P m) (ha : attached G P)
    {S : VSet n} (hs : inside (verts P) S) (hh : inH G S (2*m-1) (m-1)) :
    let X := alternate P 0
    let Y := diffV (verts P) X
    (m-1)^2 + 4 ≤ size (bipart G X Y) + m/2 ∧
      ∃ i, i%2 = 1 ∧ switchPair G P i := by sorry

theorem tenSwitch (hp : rim G P 6) (hd : missing G (verts P) ≤ 5) :
    ∃ i, switchPair G P i := by sorry

theorem switchRim (hr : rep c G) (hp : rim G P m) (ha : attached G P)
    {x y : Fin n} (hxy : markedRim c P x y) (hs : ∃ i, switchPair G P i) :
    (∃ Q, rim G Q m ∧ verts Q = verts P ∧
      ∀ j, hostColor c x y j → j ∉ colors c (cycleGraph Q)) ∧
    HasRainbowCopy c [2*m] := by sorry

theorem evenExchange (hc : critical c a b m) (he : m%2 = 0) (hm : 6 ≤ m) :
    ¬ attachedRep c m := by sorry

theorem pathSmallValues : exPath 10 9 = 29 ∧ exPath 10 8 = 24 ∧ exPath 9 8 = 22 := by sorry

theorem sixComponent (hc : critical c a b 6) :
    attachedRep c 6 ∨ ∃ G P B, rep c G ∧ rim G P 6 ∧ component G (allV n) B ∧
      inside (verts P) B ∧ (card B = 10 ∨ card B = 11) := by sorry

theorem sixTen (hc : critical c a b 6) (hr : rep c G) (hp : rim G P 6)
    (hb : component G (allV n) (verts P)) : HasRainbowCopy c [12] := by sorry

theorem sixEleven (hc : critical c a b 6) (hr : rep c G)
    {B : VSet n} (hb : component G (allV n) B) (hs : card B = 11) :
    clique G (outside B) ∧ countIn G B = 45 ∧ HasRainbowCopy c [12] := by sorry

end
end EvenForest
