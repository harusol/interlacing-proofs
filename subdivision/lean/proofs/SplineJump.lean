import SplineCommon
import Mathlib.Algebra.Ring.GeomSum

noncomputable section
namespace Spline
open Matrix Polynomial Finset
variable {R : Type*} [CommRing R] {r m : ℕ}

/-- Scaled polynomial of jumps at fine knots, with the origin moved to r*i.
Each column is a finite polynomial supported to the right of that origin. -/
def JumpData (r m : ℕ) (D : Matrix ℤ ℤ R) : Prop :=
  ∀ i : ℤ, ∃ p : R[X], (∀ l : ℤ, D l i = coeffZ p (l-r*i)) ∧
    p * (1-X)^m = (1-X^r)^m

theorem colors_jump (R : Type*) [CommRing R] (r m : ℕ) :
    colors R r m * (1-X)^m = (1-X^r)^m := by
  rw [colors, ← mul_pow, geom_sum_mul_neg]

theorem JumpData.eq_mask [IsDomain R] {D : Matrix ℤ ℤ R} (hd : JumpData r m D) :
    D = Mask r (colors R r m) := by
  ext l i
  obtain ⟨p, he, hp⟩ := hd i
  have hn : (1-X : R[X]) ≠ 0 := by
    intro h
    have he := congrArg (fun f : R[X] => f.coeff 0) h
    simp at he
  have : p = colors R r m := mul_right_cancel₀ (pow_ne_zero m hn) (hp.trans (colors_jump R r m).symm)
  rw [he, this]
  rfl

#print axioms JumpData.eq_mask
end Spline
