import SplineOrdinary
import Mathlib.Algebra.Group.ForwardDiff

noncomputable section
namespace Spline
open Polynomial Finset
variable {R : Type*} [CommRing R] {n : ℕ}

theorem ordinaryCoeff_high (R : Type*) [CommRing R] (j : Fin (n+1)) (d : ℕ) (hd : n < d) :
    ordinaryCoeff R n j.val d = 0 := by
  let p : R[X] := X^j.val * (X+1)^(n-j.val)
  have hdeg : p.natDegree < n+1 := by
    apply Nat.lt_succ_of_le
    have h1 : (X : R[X]).natDegree ≤ 1 := natDegree_X_le
    have h2 : (X+1 : R[X]).natDegree ≤ 1 := (natDegree_add_le _ _).trans
      (max_le h1 (by simp))
    have hh := Nat.add_le_add
      ((natDegree_pow_le (p := (X : R[X])) (n := j.val)).trans (Nat.mul_le_mul_left _ h1))
      ((natDegree_pow_le (p := (X+1 : R[X])) (n := n-j.val)).trans (Nat.mul_le_mul_left _ h2))
    exact natDegree_mul_le.trans (hh.trans (by omega))
  have hz := congrFun (fwdDiff_iter_eq_zero_of_degree_lt hdeg) ((d : R) - (↑(n+1 : ℕ) : R))
  rw [fwdDiff_iter_eq_sum_shift] at hz
  have ha : active n d = range (n+1+1) := by
    ext a
    simp only [active, mem_filter, mem_range]
    omega
  rw [ordinaryCoeff, ha, ← Finset.sum_range_reflect]
  refine Eq.trans ?_ hz
  apply sum_congr rfl
  intro k hk
  have hkn := Nat.le_of_lt_succ (mem_range.mp hk)
  have h : n+1+1-1-k = n+1-k := by omega
  unfold p
  rw [h, weight, Nat.choose_symm hkn, zsmul_eq_mul, eval_mul, eval_pow, eval_pow,
    eval_add, eval_one, eval_X, nsmul_eq_mul, mul_one]
  push_cast [Nat.cast_sub hkn]
  ring

/-- The degree bound just proved makes this the entire numerator, not a truncation. -/
def ordinary (R : Type*) [CommRing R] (n : ℕ) (j : Fin (n+1)) : R[X] :=
  ∑ d ∈ range (n+1), monomial d (ordinaryCoeff R n j.val d)

theorem ordinary_spec (R : Type*) [CommRing R] (n : ℕ) : Ordinary (ordinary R n) := by
  intro j d
  simp only [ordinary, finset_sum_coeff, coeff_monomial, sum_ite_eq', mem_range]
  split_ifs with h
  · rfl
  · exact (ordinaryCoeff_high R j d (by omega)).symm

#print axioms ordinary_spec
end Spline
