import EdgeKernel
import RealRooted.HermiteBiehler.OddEven
import RealRooted.Mathlib.LinearAlgebra.Matrix.Hurwitz
import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyNonneg

/-! Align the alternating rows with the classical, constant-first Hurwitz matrix. -/
noncomputable section
namespace Edge
open Polynomial Spline RealRooted

theorem H_eq (p q : ℝ[X]) : H p q = Matrix.hurwitz (oddEvenPolynomial p q).coeff := by
  ext i k
  rw [Matrix.hurwitz_apply]
  obtain ⟨u,rfl|rfl⟩ := Nat.even_or_odd' i
  · rw [evenH, coeffZ]
    by_cases h : u ≤ k
    · rw [ite_eq_right (by omega), ite_eq_left (by omega),
        show 2*k-2*u = 2*(k-u) by omega, coeff_oddEvenPolynomial_even,
        show ((k : ℤ)-↑u).toNat = k-u by omega]
    · rw [ite_eq_left (by omega), ite_eq_right (by omega)]
  · rw [oddH, coeffZ]
    by_cases h : u < k
    · rw [ite_eq_right (by omega), ite_eq_left (by omega),
        show 2*k-(2*u+1) = 2*(k-(u+1))+1 by omega, coeff_oddEvenPolynomial_odd,
        show ((k : ℤ)-↑(u+1 : ℕ)).toNat = k-(u+1) by omega]
    · rw [ite_eq_left (by omega), ite_eq_right (by omega)]

theorem H_equiv (p q : ℝ[X]) :
    TN (H p q) ↔ (Matrix.hurwitz (oddEvenPolynomial p q).coeff).IsTotallyNonneg := by
  rw [H_eq]
  exact ⟨fun h n a b ha hb => h n a b ha hb, fun h _ _ _ ha hb => h ha hb⟩

end Edge
