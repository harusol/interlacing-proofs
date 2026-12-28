import TNProductDelta
import SplineCommon

noncomputable section
namespace Spline.Grid
open Finset Polynomial
variable {R : Type*} [Field R]

theorem color_rec (R : Type*) [Field R] (r m : ℕ) (d : ℤ) :
    coeffZ (colors R r (m+1)) d = ∑ h ∈ range r, coeffZ (colors R r m) (d-h) := by
  by_cases hd : d < 0
  · rw [coeffZ, if_pos hd]
    symm
    apply sum_eq_zero
    intro i _
    exact if_pos (by omega)
  rw [coeffZ, if_neg hd, colors, pow_succ, mul_sum, finset_sum_coeff]
  apply sum_congr rfl
  intro h _
  rw [coeff_mul_X_pow', coeffZ, colors]
  split_ifs <;> first | rfl | omega | rw [show d.toNat - h = (d-h : ℤ).toNat by omega]

theorem iter_coeff (R : Type*) [Field R] (r m l x : ℕ) :
    (step r)^[m] (primitive R m l) x = coeffZ (colors R r m) ((l : ℤ)-x) := by
  induction m generalizing x with
  | zero =>
    simp only [primitive, Function.iterate_zero_apply, coeffZ, colors, pow_zero, coeff_one]
    split_ifs <;> first | rfl | omega
  | succ m ih =>
    rw [Function.iterate_succ_apply, step_primitive, step_sum, color_rec]
    apply sum_congr rfl
    intro h _
    rw [ih, Int.natCast_add, sub_add_eq_sub_sub]

variable [LinearOrder R] [IsStrictOrderedRing R]

theorem mask_entry (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (r : ℕ) (hr : 0 < r) (m i l : ℕ) :
    Mask r (colors R r m) l i = ((r : R)^m * m.factorial) *
      rows (primitive R m) (fun j => r*j) m i l := by
  rw [rows, spaced r hr, iter_coeff, Mask, Int.natCast_mul]

theorem tn_fine (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R] (m : ℕ) :
    TN (rows (primitive R m) id m) := by
  have he (i l : ℕ) : ((m.factorial : ℕ) : R) * rows (primitive R m) id m i l =
      if i = l then 1 else 0 := by
    have h := mask_entry R 1 (by decide) m i l
    simp only [Mask, colors, sum_range_one, pow_zero, one_pow, coeffZ, coeff_one,
      Nat.cast_one, one_mul] at h
    refine h.symm.trans ?_
    split_ifs <;> first | rfl | omega
  have hp : (0 : R) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  apply TN.of_noncrossing
  · intro i l
    apply nonneg_of_mul_nonneg_right _ hp
    rw [he]
    split <;> simp
  · intro i i' l l' hll hi hi'
    have e (j k : ℕ) (hj : rows (primitive R m) id m j k ≠ 0) : j = k := by
      by_contra h
      exact mul_ne_zero hp.ne' hj ((he j k).trans (if_neg h))
    rw [e i l hi, e i' l' hi']
    exact hll.le

#print axioms tn_fine
end Spline.Grid
