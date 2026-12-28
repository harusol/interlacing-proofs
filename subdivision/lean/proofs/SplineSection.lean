import SplineLace
import SplineProduct
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.Int.Interval

noncomputable section
namespace Spline
open Polynomial Finset
variable {R : Type*} [CommRing R] {r a : ℕ}

/-- The common section operator on polynomials. -/
def sect (r a : ℕ) (p : R[X]) : R[X] :=
  ∑ d ∈ range (p.natDegree+1), monomial d (p.coeff (r*d+a))

theorem coeff_sect (hr : 0 < r) (a : ℕ) (p : R[X]) (d : ℕ) :
    (sect r a p).coeff d = p.coeff (r*d+a) := by
  simp only [sect, finset_sum_coeff, coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [coeff_eq_zero_of_natDegree_lt]
    have hd := Nat.le_mul_of_pos_left d hr
    simp only [mem_range] at h
    omega

theorem coeffZ_sect (ha : a < r) (p : R[X]) (d : ℤ) :
    coeffZ (sect r a p) d = coeffZ p (r*d+a) := by
  by_cases hd : d < 0
  · have h := mul_le_mul_of_nonneg_left (show d ≤ -1 by omega) (Int.natCast_nonneg r)
    rw [mul_neg_one] at h
    simp [coeffZ, hd, show (r : ℤ)*d + a < 0 by omega]
  · have h := mul_nonneg (Int.natCast_nonneg r) (le_of_not_gt hd)
    rw [coeffZ, if_neg hd, coeffZ, if_neg (by omega), coeff_sect (by omega)]
    congr 1
    apply (Nat.cast_injective (R := ℤ))
    rw [Int.natCast_add, Int.natCast_mul, Int.toNat_of_nonneg (le_of_not_gt hd),
      Int.toNat_of_nonneg (by omega)]

theorem coeffZ_mul (p b : R[X]) (s t : ℤ) :
    coeffZ (b*p) (t-s) = ∑ l ∈ Icc s t, coeffZ p (l-s) * coeffZ b (t-l) := by
  by_cases h : t < s
  · simp [coeffZ, show t-s < 0 by omega, Icc_eq_empty_of_lt h]
  rw [mul_comm, coeffZ, if_neg (by omega), Polynomial.coeff_mul]
  symm
  apply Finset.sum_bij (fun l _ => ((l-s).toNat, (t-l).toNat))
  · intro l hl
    rw [mem_Icc] at hl
    rw [mem_antidiagonal]
    dsimp
    omega
  · intro l hl k hk he
    rw [mem_Icc] at hl hk
    have := congrArg Prod.fst he
    dsimp at this
    omega
  · rintro ⟨u, v⟩ huv
    rw [mem_antidiagonal] at huv
    dsimp at huv
    refine ⟨s + u, mem_Icc.mpr (by omega), ?_⟩
    apply Prod.ext <;> dsimp <;> omega
  · intro l hl
    rw [mem_Icc] at hl
    rw [coeffZ, coeffZ, if_neg (by omega), if_neg (by omega)]

#print axioms coeffZ_mul
end Spline
