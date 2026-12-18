import EvenForest.Equality

namespace EvenForest

open Classical
noncomputable section
variable {n m : Nat}

/- Appendix A, lines 2179–2204. The path assembled here is a single P₂ₘ. -/
variable {c : Coloring n} {G : Graph n} {P Q : WalkList n} {B : VSet n}

theorem inductionConnected (ht : pathTrial c m) (hn : pathStart m < n)
    (hd : everyMin c (m-1)) (hg : largestRepComponent c G B) :
    connected G (allV n) ∧ hasPath G (allV n) (2*m-1) := by sorry

def longestFrom (G : Graph n) (B : VSet n) (x : Fin n) (Q : WalkList n) :=
  pathOn G B Q ∧ Q.head? = some x ∧
    ∀ R, pathOn G B R → R.head? = some x → R.length ≤ Q.length

structure AttachedPath (G : Graph n) (m : Nat) (P Q : WalkList n) (B : VSet n) : Prop where
  order : 3 ≤ m
  host : 2*m < n
  conn : connected G (allV n)
  deg : m-1 ≤ minDeg G
  long : longIn G P m
  noPath : ¬ hasPath G (allV n) (2*m)
  comp : component G (outside (verts P)) B
  start : ∃ x, longestFrom G B x Q ∧ ∃ y ∈ P, adj G x y

theorem prescribedPositions (hp : AttachedPath G m P Q B) :
    Q.length ≤ m-1 ∧ ∀ x, Q.getLast? = some x →
      ∀ v ∈ P, adj G x v ↔ alternate P Q.length v := by sorry

theorem rotateOutside (hp : AttachedPath G m P Q B) (hh : 2 ≤ Q.length) :
    Q.length = m-1 ∧ verts Q = B ∧
    ∃ v, atPos P m v ∧ clique G (fun x => B x ∨ x = v) := by sorry

theorem replaceHalves (hp : AttachedPath G m P Q B) (hh : 2 ≤ Q.length) :
    threeCliques G m := by sorry

theorem wingsPath (hm : 3 ≤ m) (hr : rep c G) (hw : threeCliques G m) :
    HasRainbowCopy c [2*m] := by sorry

theorem prependOutside (hm : 3 ≤ m) (hn : 2*m < n) (hr : rep c G) (hp : longIn G P m)
    (hs : ∀ x, x ∉ P → neighbors G x = alternate P 1) :
    HasRainbowCopy c [2*m] := by sorry

theorem pathFinish (hm : 3 ≤ m) (hn : 2*m < n) (hr : rep c G)
    (hg : connected G (allV n)) (hd : m-1 ≤ minDeg G) (hp : longIn G P m) :
    HasRainbowCopy c [2*m] := by sorry

theorem pathBase (hm : 3 ≤ m) (hn : 2*m ≤ n) (hb : n ≤ pathStart m) :
    antiRamsey n [2*m] ≤ max (C m) (L m n+1) := by sorry

theorem pathStep (hm : 3 ≤ m) (hn : pathStart m < n)
    (ih : antiRamsey (n-1) [2*m] ≤ L m (n-1)+1) :
    antiRamsey n [2*m] ≤ L m n+1 := by sorry

-- Theorem A.1, Yuan 1 (even specialization). This is also (1.2), second line.
theorem yuanEvenPath (hm : 3 ≤ m) (hn : 2*m ≤ n) :
    antiRamsey n [2*m] = max (C m) (L m n+1) := by sorry

end
end EvenForest
