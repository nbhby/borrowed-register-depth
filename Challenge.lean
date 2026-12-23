module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.RingTheory.Coprime.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section

/-!
# Returning a borrowed register

Read the rules in chronological order. A Word records the two call counts
and the coefficients p, s, t of (h + p*x, y + s*h + t*x). Factor counts
admissible products. The second statement tests all input column vectors.
The only holes are the two statements supplied by Solution.
-/
namespace ReturnDepth
variable {R : Type*} [Ring R] {A B : R}

/-- Factor A B n t means that t is a sum of n products c*d with A*c=c*B and B*d=d*A. The empty sum is zero. -/
inductive Factor (A B : R) : ℕ → R → Prop
  | zero : Factor A B 0 0
  | add {n : ℕ} {t c d : R} : Factor A B n t → A*c = c*B → B*d = d*A →
      Factor A B (n+1) (t+c*d)

/-- Word A B w r p s t records a finite sequence with w writes and r reads. Its outputs are h+p*x and y+s*h+t*x for unchanged x. -/
inductive Word (A B : R) : ℕ → ℕ → R → R → R → Prop
  | nil : Word A B 0 0 0 0 0
  | write {w r : ℕ} {p s t d : R} : Word A B w r p s t → B*d = d*A →
      Word A B (w+1) r (p+d) s t
  | read {w r : ℕ} {p s t c : R} : Word A B w r p s t → A*c = c*B →
      Word A B w (r+1) p (s+c) (t+c*p)

variable {w r n : ℕ} {p s t : R}

/-- A nonzero target of minimum admissible product length n has minimum total call count 2*n+2 when both leakage coefficients vanish. -/
theorem exact_depth (h : Factor A B n t) (ht : t ≠ 0)
    (hm : ∀ k, Factor A B k t → n ≤ k) :
    IsLeast {l : ℕ | ∃ w r, l=w+r ∧ Word A B w r 0 0 t} (2*n+2) := by
  sorry

end ReturnDepth

namespace ReturnDepth
/-- Two by two matrices over R. -/
abbrev M (R : Type) := Matrix (Fin 2) (Fin 2) R
/-- The fixed operator on the input and output spaces. -/
def src (R : Type) [CommRing R] : M R := !![3,10;1,3]
/-- The fixed operator on the borrowed space. -/
def aux (R : Type) [CommRing R] : M R := !![3,5;2,3]
end ReturnDepth

namespace ReturnDepth
open Matrix
variable {R : Type} [CommRing R]
/-- Two-component column vectors over R. -/
abbrev Vec (R : Type) := Fin 2 → R

/-- Final auxiliary and output vectors under the three transfer coefficients p,s,t. -/
def vectorAct (p s t : M R) (x h y : Vec R) :=
  (h + p.mulVec x, y + s.mulVec h + t.mulVec x)

/-- Total lengths of protocols restoring h and adding x to y for every input triple. -/
def physicalDepths (R : Type) [CommRing R] :=
  {l : ℕ | ∃ w r p s t, l=w+r ∧ Word (src R) (aux R) w r p s t ∧
     ∀ x h y, vectorAct p s t x h y = (h,y+x)}

/-- The identity transfer costs six calls over the integers and four over the rationals and every nontrivial finite residue ring. -/
theorem six_vs_four : IsLeast (physicalDepths ℤ) 6 ∧
    (∀ n : ℕ, 1 < n → IsLeast (physicalDepths (ZMod n)) 4) ∧
    IsLeast (physicalDepths ℚ) 4 := by
  sorry
end ReturnDepth
