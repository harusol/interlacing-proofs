import EulerianField
import TNProductMask

noncomputable section
namespace Spline.Eulerian
open Matrix Polynomial

theorem cast_entry (R : Type*) [CommRing R] (n : ℕ) (l k : ℤ) :
    (Int.castRingHom R) (Lace (ordinary ℤ n) l k) = Lace (ordinary R n) l k := by
  unfold Lace
  rw [binomial, binomial, map_sum]
  apply Finset.sum_congr rfl
  intro a _
  simp only [powers, apply_ite (Int.castRingHom R), map_zero, map_mul, map_pow, map_neg,
    map_one, map_natCast, map_add, map_intCast]

theorem cast_det (R : Type*) [CommRing R] (n m : ℕ) (a b : Fin m → ℤ) :
    (((Lace (ordinary ℤ n)).submatrix a b).det : R) =
      ((Lace (ordinary R n)).submatrix a b).det := by
  change (Int.castRingHom R) _ = _
  rw [RingHom.map_det]
  congr 1
  ext i j
  exact cast_entry _ _ _ _

theorem ordinary_all (R : Type*) [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] (n : ℕ) :
    TN (Lace (ordinary R n)) := by
  intro m a b ha hb
  have h := ordinary_field ℚ n m a b ha hb
  rw [← cast_det] at h ⊢
  have hi : 0 ≤ ((Lace (ordinary ℤ n)).submatrix a b).det := by exact_mod_cast h
  exact_mod_cast hi

/-- Fully interlacing common sections, arbitrary positive stride and arbitrary mask exponent. -/
theorem sections_all (R : Type*) [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (n m : ℕ) {a r : ℕ} (ha : a < r) :
    TN (Lace (fun j => sect r a (colors R r m * ordinary R n j))) :=
  common_all m ha _ (ordinary_all R n)

/-- The polynomials of the colored formula use exponent n, not n+1. -/
theorem colored_all (R : Type*) [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (n : ℕ) {r : ℕ} (hr : 0 < r) : TN (Lace (colored R n r)) :=
  colored_of_ordinary hr (ordinary_all R n)

#print axioms ordinary_all
#print axioms sections_all
#print axioms colored_all
end Spline.Eulerian
