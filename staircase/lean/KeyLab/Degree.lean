import KeyLab.Vanishing
import KeyLab.Numerator
import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
Newton interpolation of the actual isobaric specialization.
The leading coefficient is strictly positive for every reduced word.
-/
namespace KeyLab
noncomputable section
open Polynomial Finset fwdDiff

theorem forward_P (n : ℕ) (a : Word) (r k : ℕ) :
    Δ_[1]^[r] (P n a) k = J a ((aug n)^r * seed n k) := by
  induction r generalizing k with
  | zero => rw [pow_zero, one_mul]; rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', fwdDiff, ih, ih, ← J_sub,
      seed_pow n (k+1), seed_pow n k, pow_succ', pow_succ (aug n) r, aug]
    congr 1
    ring

theorem forward_P_zero (n : ℕ) (a : Word) (r : ℕ) :
    Δ_[1]^[r] (P n a) 0 = J a ((aug n)^r) := by
  rw [forward_P, seed_pow, pow_zero, mul_one]

def curve (n : ℕ) (a : Word) : ℝ[X] :=
  ∑ j ∈ range (a.length+1),
    C ((J a ((aug n)^j) : ℝ) / (Nat.factorial j : ℝ)) * descPochhammer ℝ j

theorem curve_eval (n : ℕ) (a : Word) (k : ℕ) :
    (curve n a).eval (k : ℝ) = P n a k := by
  have h := shift_eq_sum_fwdDiff_iter (1 : ℕ) (P n a) k 0
  simp only [nsmul_eq_mul, Nat.cast_id, mul_one, zero_add, forward_P_zero] at h
  rw [curve, eval_finset_sum, h, Int.cast_sum]
  apply sum_congr_of_eq_on_inter
  · intro j _ hj
    rw [mem_range] at hj
    rw [eval_mul, eval_C, div_mul_eq_mul_div, mul_div_assoc, ← Nat.cast_choose_eq_descPochhammer_div,
      Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
  · intro j _ hj
    rw [mem_range] at hj
    rw [(Van.pow (atOne_aug n) j).J_zero (by omega : a.length < j), mul_zero, Int.cast_zero]
  intro j _ _
  rw [eval_mul, eval_C, div_mul_eq_mul_div, mul_div_assoc, ← Nat.cast_choose_eq_descPochhammer_div,
    Int.cast_mul, Int.cast_natCast, mul_comm]

theorem curve_bound (n : ℕ) (a : Word) : (curve n a).natDegree ≤ a.length := by
  apply natDegree_sum_le_of_forall_le
  intro i hi
  exact (natDegree_C_mul_le _ _).trans (by
    rw [descPochhammer_natDegree]
    exact mem_range_succ_iff.mp hi)

theorem curve_top (n : ℕ) (a : Word) :
    (curve n a).coeff a.length = (J a ((aug n)^a.length) : ℝ) / (Nat.factorial a.length : ℝ) := by
  rw [curve, finset_sum_coeff, sum_eq_single_of_mem a.length (mem_range.mpr (by omega))]
  · rw [coeff_C_mul]
    have hm : (descPochhammer ℝ a.length).coeff a.length = 1 := by
      simpa [leadingCoeff, descPochhammer_natDegree] using (monic_descPochhammer ℝ a.length).coeff_natDegree
    rw [hm, mul_one]
  intro j hj hj'
  rw [mem_range] at hj
  apply coeff_eq_zero_of_natDegree_lt
  exact lt_of_le_of_lt (natDegree_C_mul_le _ _) (by rw [descPochhammer_natDegree]; omega)

theorem curve_top_pos {n : ℕ} {a : Word} (ha : Valid n a) (hr : Reduced a) :
    0 < (curve n a).coeff a.length := by
  rw [curve_top]
  apply div_pos
  · exact_mod_cast (top_difference n a.length a ha rfl).2 hr
  exact_mod_cast Nat.factorial_pos _

theorem curve_degree {n : ℕ} {a : Word} (ha : Valid n a) (hr : Reduced a) :
    (curve n a).natDegree = a.length :=
  natDegree_eq_of_le_of_coeff_ne_zero (curve_bound _ _) (curve_top_pos ha hr).ne'

theorem curve_congr {n : ℕ} {a b : Word} (ha : Reduced a) (hb : Reduced b)
    (he : perm a = perm b) : curve n a = curve n b := by
  have hl := le_antisymm (ha.le_length he) (hb.le_length he.symm)
  simp only [curve, hl, J, act_unique ha hb he]

/-- The genuine polynomial associated with the permutation. -/
def specPoly {n : ℕ} {w : Perm} (hw : InRank n w) := curve n (expression hw)

/-- Its ordinary generating numerator at the actual degree. -/
def keyH {n : ℕ} {w : Perm} (hw : InRank n w) := H (specPoly hw)

theorem specPoly_degree {n : ℕ} {w : Perm} (hw : InRank n w) :
    (specPoly hw).natDegree = invCount n w := by
  rw [specPoly, curve_degree (expression_valid hw) (expression_reduced hw), expression_length]

theorem specPoly_eval {n : ℕ} {w : Perm} (hw : InRank n w) {a : Word} (ha : Reduced a)
    (he : perm a = w) (k : ℕ) : (specPoly hw).eval (k : ℝ) = P n a k := by
  rw [specPoly, curve_congr (expression_reduced hw) ha ((expression_perm hw).trans he.symm),
    curve_eval]

theorem keyH_spec {n : ℕ} {w : Perm} (hw : InRank n w) {a : Word} (ha : Reduced a)
    (he : perm a = w) :
    (keyH hw : PowerSeries ℝ) =
      PowerSeries.mk (fun k => (P n a k : ℝ)) * (1-PowerSeries.X)^(invCount n w+1) := by
  rw [keyH, H_spec, specPoly_degree]
  simp only [specPoly_eval hw ha he]

end
end KeyLab
