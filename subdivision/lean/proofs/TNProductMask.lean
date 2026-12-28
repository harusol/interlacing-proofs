import TNProductField
import SplineColored
import Mathlib.Algebra.Order.Field.Rat

noncomputable section
namespace Spline
open Matrix Polynomial

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem mask_det_cast (R : Type*) [CommRing R] (r m n : ℕ) (a b : Fin n → ℤ) :
    (((Mask r (colors ℤ r m)).submatrix a b).det : R) =
      ((Mask r (colors R r m)).submatrix a b).det := by
  change (Int.castRingHom R) _ = _
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, submatrix_apply, Mask, coeffZ,
    apply_ite (Int.castRingHom R), map_zero, ← coeff_map, colors, Polynomial.map_pow,
    Polynomial.map_sum, Polynomial.map_X]

/-- Arbitrary stride and exponent; no hypothesis on spline refinements. -/
theorem mask_all (R : Type*) [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (r m : ℕ) (hr : 0 < r) : TN (Mask r (colors R r m)) := by
  intro n a b ha hb
  have h := mask_field ℚ r m hr n a b ha hb
  rw [← mask_det_cast] at h ⊢
  have hi : 0 ≤ ((Mask r (colors ℤ r m)).submatrix a b).det := by exact_mod_cast h
  exact_mod_cast hi

theorem common_all {q r a : ℕ} [NeZero q] (m : ℕ) (ha : a < r)
    (P : Fin q → R[X]) (hp : TN (Lace P)) :
    TN (Lace (fun j => sect r a (colors R r m * P j))) :=
  common_section m ha (mask_all R r m (by omega)) P hp

theorem colored_of_ordinary {n r : ℕ} (hr : 0 < r) (h : TN (Lace (ordinary R n))) :
    TN (Lace (colored R n r)) := common_all n hr _ h

#print axioms mask_all
#print axioms common_all
#print axioms colored_of_ordinary
end Spline
