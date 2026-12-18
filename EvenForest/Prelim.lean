import EvenForest.Graph

namespace EvenForest

open Classical
noncomputable section
variable {n m : Nat}

/- §1.1–1.3. Single-component patterns are permitted in auxiliary statements. -/
def allEven (F : List Nat) := ∀ k ∈ F, 2 ≤ k ∧ k % 2 = 0
def matching (m : Nat) := List.replicate m 2
def pair (a b : Nat) := [2*a, 2*b]
def D (m : Nat) := [2*m-2, 2]
def copyIn (G : Graph n) (F : List Nat) :=
  ∃ ps, IsCopy F ps ∧ subgraph (onEdges (ps.flatMap pathEdges)) G
/-- Non-induced pattern containment, tested on each realization of F. -/
def contained (H F : List Nat) :=
  ∀ (N : Nat) (ps : List (WalkList N)), IsCopy F ps →
    copyIn (onEdges (ps.flatMap pathEdges)) H
def splitOrders (F : List Nat) (a b : Nat) :=
  ∃ U V, U ≠ [] ∧ V ≠ [] ∧ F.Perm (U ++ V) ∧ U.sum = 2*a ∧ V.sum = 2*b

variable {F H : List Nat} {a b : Nat} {c : Coloring n} {G : Graph n}

-- §1.1 and §1.3, maximum-avoiding convention.
theorem monotoneAR (hsub : contained H F) (hn : F.sum ≤ n) :
    antiRamsey n H ≤ antiRamsey n F := by sorry

theorem mergeColors (hc : avoids c F) {q : Nat} (hq : 1 ≤ q) (hu : q ≤ UsesColors c) :
    ∃ f : Nat → Nat, UsesColors (f ∘ c) = q ∧ avoids (f ∘ c) F := by sorry

theorem threshold (F : List Nat) (n q : Nat) :
    antiRamsey n F ≤ q ↔ ∀ c : Coloring n, UsesColors c = q+1 → HasRainbowCopy c F := by sorry

theorem extendRainbow (hc : rainbow c G) : ∃ R, rep c R ∧ subgraph G R := by sorry

theorem repSize (hr : rep c G) : size G = UsesColors c := by sorry

theorem exchange (hr : rep c G) (e : Edge n) : rep c (swapIn c G e) := by sorry

theorem repCopy (hr : rep c G) (hcopy : copyIn G F) : HasRainbowCopy c F := by sorry

theorem deletionLoss (hr : rep c G) (v : Fin n) : lose c v ≤ deg G v := by sorry

theorem deletionBound (hf : avoids c F) (v : Fin n) :
    UsesColors c ≤ antiRamsey (n-1) F + lose c v := by sorry

theorem deletionMin (hf : avoids c F) :
    everyMin c (UsesColors c - antiRamsey (n-1) F) := by sorry

-- External matching inputs CLT, FKSS, HY. Equations (1.1), (1.2).
theorem matchingSpanning (hm : 3 ≤ m) :
    antiRamsey (2*m) (matching m) = max (K m+1) (L m (2*m)) := by sorry

theorem matchingNonspanning (hm : 3 ≤ m) (hn : 2*m < n) :
    antiRamsey n (matching m) = max (K m) (L m n) := by sorry

-- Internal elementary cases and conversion to the original API.
def oppositePairs : Coloring 4 := fun e =>
  if e.val.1.val + e.val.2.val = 3 then 0
  else if (e.val.1.val + e.val.2.val)%2 = 0 then 1 else 2

theorem oppositePairConstruction : UsesColors oppositePairs = 3 ∧ avoids oppositePairs (matching 2) := by sorry

theorem twoEdgesAvoidance (d : Coloring n) :
    avoids d (matching 2) ↔ ∀ e f, apart (incident e) (incident f) → d e = d f := by sorry

theorem twoEdgesFour : antiRamsey 4 (matching 2) = 3 := by sorry

theorem twoEdgesLarger (hn : 5 ≤ n) : antiRamsey n (matching 2) = 1 := by sorry

theorem matchingBranches (hm : 3 ≤ m) :
    (max (K m+1) (L m (2*m)) = if m ≤ 6 then L m (2*m) else K m+1) := by sorry

theorem antiRamsey_matching (n m : Nat) (hm : 2 ≤ m) (hn : 2*m ≤ n) :
    antiRamsey n (List.replicate m 2) = matchingValue n m := by sorry

-- §1.3 reductions.
theorem sandwich (he : allEven F) (hs : F.sum = 2*m) :
    contained (matching m) F ∧ contained F [2*m] := by sorry

theorem splitExists (hf : IsEvenLinearForest F) (hs : F.sum = 2*m) (h2 : 2 ∉ F) :
    ∃ a b, 2 ≤ a ∧ a ≤ b ∧ a+b = m ∧ splitOrders F a b := by sorry

theorem concatenate (hs : splitOrders F a b) : contained F (pair a b) := by sorry

theorem reserveEdge (hf : allEven F) (hs : F.sum = 2*m) (hm : 2 ≤ m) (h2 : 2 ∈ F) :
    contained F (D m) := by sorry

theorem onlyTwoEdges (hf : IsEvenLinearForest F) (hs : F.sum = 4) : F = [2,2] := by sorry

theorem onlyTwoFours (hf : IsEvenLinearForest F) (hs : F.sum = 8) (h2 : 2 ∉ F) :
    F = [4,4] := by sorry

-- External FGLX, Theorem 10 as used at m = 4.
theorem fangTwoFours (hn : 8 ≤ n) :
    antiRamsey n [4,4] = max (C 4) (L 4 n) := by sorry

/- §2. Positive edge codes start at 2, leaving 0 and 1 available. -/
def edgeCode (e : Edge n) := 2 + n*e.val.1.val + e.val.2.val
def cliqueColor (S : VSet n) : Coloring n := fun e => if endsIn S e then edgeCode e else 0
def linearColor (S : VSet n) : Coloring n := fun e => if meets S e then edgeCode e else 0

variable {S : VSet n}

-- Lemmas 2.1 and 2.2 include odd components and single paths.
theorem cliqueKConstruction (hm : 2 ≤ m) (hn : 2*m ≤ n) (hs : F.sum = 2*m)
    (hf : ∀ k ∈ F, 2 ≤ k) (hS : card S = 2*m-3) :
    UsesColors (cliqueColor S) = K m ∧ avoids (cliqueColor S) F := by sorry

theorem cliqueKLower (hm : 2 ≤ m) (hn : 2*m ≤ n) (hs : F.sum = 2*m)
    (hf : ∀ k ∈ F, 2 ≤ k) : K m ≤ antiRamsey n F := by sorry

theorem cliqueCConstruction (hm : 2 ≤ m) (hn : 2*m ≤ n) (hs : F.sum = 2*m)
    (hf : ∀ k ∈ F, 3 ≤ k) (hS : card S = 2*m-2) :
    UsesColors (cliqueColor S) = C m ∧ avoids (cliqueColor S) F := by sorry

theorem cliqueCLower (hm : 2 ≤ m) (hn : 2*m ≤ n) (hs : F.sum = 2*m)
    (hf : ∀ k ∈ F, 3 ≤ k) : C m ≤ antiRamsey n F := by sorry

-- Lemma 2.3 and Corollary 2.4.
theorem linearConstruction (hm : 3 ≤ m) (hn : 2*m ≤ n) (hs : F.sum = 2*m)
    (hf : allEven F) (hS : card S = m-2) :
    UsesColors (linearColor S) = L m n ∧ avoids (linearColor S) F := by sorry

theorem linearLower (hm : 3 ≤ m) (hn : 2*m ≤ n) (hs : F.sum = 2*m)
    (hf : allEven F) : L m n ≤ antiRamsey n F := by sorry

theorem pairLower (ha : 2 ≤ a) (hb : 2 ≤ b) (hs : a+b = m) (hn : 2*m ≤ n) :
    max (C m) (L m n) ≤ antiRamsey n (pair a b) := by sorry

-- (1.4), also used to delimit the initial range in Appendix A.
def pairStart (m : Nat) := (5*m-1)/2
def baseDegree (m : Nat) := if m%2 = 1 then m-2 else m/2-1

theorem crossover (hm : 4 ≤ m) (hn : 2*m ≤ n) :
    (C m ≤ L m n ↔ pairStart m ≤ n) := by sorry

theorem baseGap (hm : 4 ≤ m) :
    2*m < pairStart m ∧ L m (pairStart m)+1 = C m + baseDegree m ∧
    (C m < L m (pairStart m) ↔ 5 ≤ m) := by sorry

theorem linearStep (hm : 3 ≤ m) (hn : 2*m < n) : L m n = L m (n-1) + (m-2) := by sorry

end
end EvenForest
