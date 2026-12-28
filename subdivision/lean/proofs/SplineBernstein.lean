import SplineCommon
import Mathlib.Algebra.Polynomial.Degree.Operations

noncomputable section
namespace Spline
open Polynomial Finset
variable {R : Type*} [CommRing R]

def bern (R : Type*) [CommRing R] (n k : ℕ) : R[X] :=
  X^k * (C (n.choose k : R) * (1-X)^(n-k))

def expansion (n : ℕ) (w : ℕ → R) : R[X] :=
  ∑ k ∈ range (n+1), C (w k) * bern R n k

theorem expansion_unique [IsDomain R] [CharZero R] (n : ℕ) {w z : ℕ → R}
    (h : expansion n w = expansion n z) (k : ℕ) (hk : k ≤ n) : w k = z k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have he := congrArg (fun p : R[X] => p.coeff k) h
    simp only [expansion, finset_sum_coeff, coeff_C_mul] at he
    have hz := sub_eq_zero.mpr he
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem k (mem_range.mpr (by omega))] at hz
    · rw [← sub_mul, bern, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, coeff_C_mul,
        coeff_zero_eq_eval_zero] at hz
      have hne : (n.choose k : R) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk).ne'
      simp [hne, sub_eq_zero] at hz
      exact hz
    · intro i _ hi
      rcases lt_or_gt_of_ne hi with hil | hil
      · rw [ih i hil (by omega), sub_self]
      · simp [bern, coeff_X_pow_mul', not_le.mpr hil]

theorem expansion_power (n : ℕ) (d : R) :
    expansion n (fun k => d^(n-k) * (d+1)^k) = (C d+X)^n := by
  have he : C d+X = X * C (d+1) + (1-X) * C d := by simp only [map_add, map_one]; ring
  rw [he, add_pow]
  apply sum_congr rfl
  intro k _
  simp only [bern, map_mul, map_pow, C_eq_natCast, mul_pow]
  ring

#print axioms expansion_unique
#print axioms expansion_power
end Spline
