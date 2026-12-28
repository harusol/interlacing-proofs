import Roots29.Core
import Rank29.Continuation
import Mathlib.Algebra.Polynomial.Inductions

/-!
Integer coefficient bounds. Evaluation at a single positive integer larger
than twice the coefficient bound separates all such polynomials.
-/
namespace KeyLab.Full
noncomputable section
open Polynomial Finset Sparse Kernel

def Small (p : ℝ[X]) (B : ℤ) : Prop :=
  ∀ i, ∃ a : ℤ, p.coeff i = (a : ℝ) ∧ |a| ≤ B

section Bounds
variable {p q : ℝ[X]} {B C' : ℤ}

theorem Small.add (hp : Small p B) (hq : Small q C') :
    Small (p+q) (B+C') := by
  intro i
  obtain ⟨a,ha,ha'⟩ := hp i
  obtain ⟨b,hb,hb'⟩ := hq i
  refine ⟨a+b,?_,(abs_add_le a b).trans (add_le_add ha' hb')⟩
  rw [coeff_add, ha, hb, Int.cast_add]

theorem Small.sub (hp : Small p B) (hq : Small q C') :
    Small (p-q) (B+C') := by
  intro i
  obtain ⟨a,ha,ha'⟩ := hp i
  obtain ⟨b,hb,hb'⟩ := hq i
  refine ⟨a-b,?_,?_⟩
  · rw [coeff_sub, ha, hb, Int.cast_sub]
  rw [sub_eq_add_neg]
  exact (abs_add_le a (-b)).trans (add_le_add ha' (by rwa [abs_neg]))

theorem Small.mono (hp : Small p B) (h : B ≤ C') : Small p C' := by
  intro i
  obtain ⟨a,ha,ha'⟩ := hp i
  exact ⟨a,ha,ha'.trans h⟩

theorem Small.nonneg (hp : Small p B) : 0 ≤ B := by
  obtain ⟨a,_,ha⟩ := hp 0
  exact (abs_nonneg a).trans ha

theorem Small.mulC (hp : Small p B) (a : ℤ) :
    Small (C (a : ℝ) * p) (|a| * B) := by
  intro i
  obtain ⟨b,hb,hb'⟩ := hp i
  refine ⟨a*b,?_,?_⟩
  · rw [coeff_C_mul, Int.cast_mul, hb]
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left hb' (abs_nonneg _)

theorem Small.zsmul (hp : Small p B) (a : ℤ) :
    Small (a • p) ((a.natAbs : ℤ)*B) := by
  rw [zsmul_eq_mul, ← C_eq_intCast, Int.natCast_natAbs]
  exact hp.mulC a

theorem Small.mulX (hp : Small p B) : Small (X*p) B := by
  intro i
  cases i with
  | zero => exact ⟨0,by simp,by simpa using hp.nonneg⟩
  | succ i => rw [coeff_X_mul]; exact hp i

theorem Small.divX (hp : Small p B) : Small p.divX B := by
  intro i
  rw [coeff_divX]
  exact hp _

theorem Small.eval_int (hp : Small p B) (n : ℤ) :
    ∃ a : ℤ, p.eval (n : ℝ) = (a : ℝ) := by
  let a (i : ℕ) := (hp i).choose
  have ha (i : ℕ) : p.coeff i = a i := (hp i).choose_spec.1
  refine ⟨∑ i ∈ p.support, a i * n^i,?_⟩
  rw [eval_eq_sum]
  simp only [Polynomial.sum_def, ha, Int.cast_sum, Int.cast_mul, Int.cast_pow]

theorem Small.zero_of_eval (hp : Small p B) {n : ℤ} (h : B < n)
    (he : p.eval (n : ℝ) = 0) : p = 0 := by
  have hn : 0 < n := hp.nonneg.trans_lt h
  induction hdp : p.natDegree using Nat.strong_induction_on generalizing p with
  | h d ih =>
    obtain ⟨a,ha,ha'⟩ := hp 0
    obtain ⟨b,hb⟩ := hp.divX.eval_int n
    have hx := congrArg (fun q : ℝ[X] => q.eval (n : ℝ)) (X_mul_divX_add p)
    simp only [eval_add, eval_mul, eval_X, eval_C, ha, hb, he] at hx
    have hh : n * b + a = 0 := by exact_mod_cast hx
    have hb0 : b = 0 := by
      by_contra hne
      have h₁ : (1 : ℤ) ≤ |b| := Int.add_one_le_of_lt (abs_pos.mpr hne)
      have h₂ := mul_le_mul_of_nonneg_left h₁ hn.le
      rw [mul_one] at h₂
      have h₃ : n * |b| = |a| := by rw [← abs_of_pos hn, ← abs_mul, show n*b = -a by omega, abs_neg]
      rw [h₃] at h₂
      omega
    have h0 : p.coeff 0 = 0 := by rw [ha, show a = 0 by rw [hb0, mul_zero] at hh; omega]; simp
    by_cases hd : d = 0
    · rw [eq_C_of_natDegree_eq_zero (hdp.trans hd), h0, map_zero]
    have hdeg : p.divX.natDegree < d := by rw [natDegree_divX_eq_natDegree_tsub_one, hdp]; omega
    have hzero := ih _ hdeg hp.divX (by rw [hb,hb0,Int.cast_zero]) rfl
    rw [← X_mul_divX_add p, hzero, h0, map_zero, mul_zero, add_zero]

theorem Small.unique_eval (hp : Small p B) (hq : Small q C') {n : ℤ} (h : B+C' < n)
    (he : p.eval (n : ℝ) = q.eval (n : ℝ)) : p = q := by
  apply sub_eq_zero.mp
  exact (hp.sub hq).zero_of_eval h (by rw [eval_sub, he, sub_self])

end Bounds
end
end KeyLab.Full
