import EdgeKernel
import RealRooted.Basic.Coefficients

/-! The degree and nonvanishing assertions needed at each face size. -/
noncomputable section
namespace Edge
open Polynomial Finset Spline RealRooted

variable {r s : ℕ} {q : ℝ[X]}

def B (r : ℕ) := ∑ d ∈ range r, (X : ℝ[X])^d

theorem B_coeff (r k : ℕ) : (B r).coeff k = if k < r then 1 else 0 := by
  simp [B, coeff_X_pow]

theorem B_nn (r : ℕ) : HasNonnegCoeffs (B r) := by
  intro k
  rw [B_coeff]
  split <;> simp

theorem B_deg (hr : 0 < r) : (B r).natDegree = r-1 := by
  apply le_antisymm
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    rw [B_coeff, ite_eq_right (by omega)]
  · apply le_natDegree_of_ne_zero
    rw [B_coeff, ite_eq_left (by omega)]
    exact one_ne_zero

theorem B_ne (hr : 0 < r) : B r ≠ 0 := by
  intro h
  have e := B_coeff r 0
  rw [h, coeff_zero, ite_eq_left hr] at e
  exact zero_ne_one e

theorem pow_nn (s : ℕ) (h : HasNonnegCoeffs q) : HasNonnegCoeffs (q^s) := by
  induction s with
  | zero => rw [pow_zero]; exact hasNonnegCoeffs_one
  | succ s ih => rw [pow_succ]; exact ih.mul h

theorem T_nn (hr : 0 < r) (s d : ℕ) (h : HasNonnegCoeffs q) :
    HasNonnegCoeffs (T r s d q) := by
  intro k
  rw [T, coeff_sect hr]
  exact ((pow_nn d hasNonnegCoeffs_X).mul ((pow_nn s (B_nn r)).mul h)) _

theorem T_const (hr : 0 < r) (s : ℕ) (q : ℝ[X]) : (T r s 0 q).coeff 0 = q.coeff 0 := by
  rw [T, coeff_sect hr, pow_zero, one_mul, mul_zero, add_zero]
  change ((B r)^s * q).coeff 0 = _
  have hc : (B r).coeff 0 = 1 := by rw [B_coeff, ite_eq_left hr]
  induction s with
  | zero => simp
  | succ s ih => rw [pow_succ', mul_assoc]; simp [ih, hc]

theorem T_upper {d : ℕ} (hd : d < r) (hq : q.natDegree ≤ s) :
    (T r s d q).natDegree ≤ s := by
  have hr : 0 < r := by omega
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw [T, coeff_sect hr]
  apply coeff_eq_zero_of_natDegree_lt
  have ht := Nat.mul_le_mul_left r hk
  have hm : s*(r-1)+s = r*s := by
    rw [← Nat.mul_succ, show (r-1).succ = r by omega, Nat.mul_comm]
  have ht' : r*(s+1) ≤ r*k := ht
  rw [Nat.mul_succ] at ht'
  refine lt_of_le_of_lt (natDegree_mul_le_of_le (le_of_eq (natDegree_X_pow (R := ℝ) d))
    (natDegree_mul_le_of_le (natDegree_pow_le_of_le s (B_deg hr).le) hq)) ?_
  omega

/-- Inserting the constant term of B preserves a positive coefficient. -/
theorem B_mul_pos (hr : 0 < r) (hq : HasNonnegCoeffs q) (k : ℕ) (hk : 0 < q.coeff k) :
    0 < (B r * q).coeff k := by
  rw [coeff_mul]
  refine sum_pos' (fun a _ => mul_nonneg (B_nn r _) (hq _)) ⟨(0,k), ?_, ?_⟩
  · simp
  · simp [B_coeff, hr, hk]

theorem T_last_pos (hr : 0 < r) (hs : 0 < s) (hq : HasNonnegCoeffs q)
    (hd : q.natDegree = s) : 0 < (T r s (r-1) q).coeff s := by
  have hne : q ≠ 0 := by intro e; simp [e] at hd; omega
  let f := (B r)^(s-1) * q
  have hfn : HasNonnegCoeffs f := (pow_nn _ (B_nn r)).mul hq
  have hf : f ≠ 0 := mul_ne_zero (pow_ne_zero _ (B_ne hr)) hne
  have deg : f.natDegree + (r-1) = r*s := by
    unfold f
    rw [natDegree_mul (pow_ne_zero _ (B_ne hr)) hne,
      natDegree_pow, B_deg hr, hd]
    calc
      _ = ((s-1)+1)*(r-1)+s := by ring
      _ = _ := by rw [Nat.sub_add_cancel hs, ← Nat.mul_succ, show (r-1).succ = r by omega, Nat.mul_comm]
  rw [T, coeff_sect hr, add_zero, ← deg, coeff_X_pow_mul]
  have he : colors ℝ r s * q = B r * f := by
    unfold f
    rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hs]
    rfl
  rw [he]
  exact B_mul_pos hr hfn _ (hfn.pos_leadingCoeff hf)

end Edge
