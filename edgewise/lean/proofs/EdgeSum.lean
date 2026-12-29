import EdgeDegree
import RealRooted.Wagner.LeftSum

/-! A common left interlacer survives finite sums, including vanishing summands. -/
noncomputable section
namespace Edge
open Polynomial Finset Spline RealRooted
variable {p q f g : ℝ[X]} {r s : ℕ}

/-- The left side is held fixed. Only the right side may vanish. -/
def Above (p q : ℝ[X]) : Prop := HasNonnegCoeffs q ∧ (q = 0 ∨ StrictInterl p q)

theorem Above.add (hf : Above p f) (hg : Above p g) : Above p (f+g) := by
  refine ⟨hf.1.add hg.1, ?_⟩
  rcases hf.2 with e|a
  · rw [e,zero_add]; exact hg.2
  rcases hg.2 with e|b
  · rw [e,add_zero]; exact hf.2
  exact Or.inr (a.add_of_left b (hf.1.pos_leadingCoeff a.2.1.1)
    (hg.1.pos_leadingCoeff b.2.1.1))

theorem Above.sum {I : Finset ℕ} {F : ℕ → ℝ[X]} (h : ∀ i ∈ I, Above p (F i)) :
    Above p (∑ i ∈ I, F i) := by
  induction I using Finset.induction_on with
  | empty => rw [sum_empty]; exact ⟨hasNonnegCoeffs_zero,Or.inl rfl⟩
  | @insert i t hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h _ (mem_insert_of_mem hj))

theorem T_expand (hr : 0 < r) (s : ℕ) (q : ℝ[X]) :
    T r (s+1) 0 q = ∑ d ∈ range r, T r s d q := by
  ext k
  simp only [T, finsetSum_coeff, coeff_sect hr, colors, pow_zero, one_mul, pow_succ',
    mul_assoc, sum_mul]

/-- The simplex uses one more geometric factor than its boundary. -/
theorem T_difference (hr : 0 < r) (s : ℕ) (q b : ℝ[X]) :
    T r (s+1) 0 q - T r s 0 b =
      T r s 0 (q-b) + ∑ d ∈ Ico 1 r, T r s d q := by
  rw [T_expand hr, ← sum_range_add_sum_Ico _ (show 1 ≤ r from hr), sum_range_one,
    add_sub_right_comm]
  congr 1
  ext k
  simp only [T, coeff_sub, coeff_sect hr, mul_sub]

/-- The boundary difference always acquires a positive top coefficient. -/
theorem difference_top (hr : 2 ≤ r) (hs : 0 < s) (hq : HasNonnegCoeffs q)
    (hd : q.natDegree = s) {b : ℝ[X]} (ht : HasNonnegCoeffs (q-b)) :
    0 < (T r (s+1) 0 q - T r s 0 b).coeff s := by
  have hr' : 0 < r := by omega
  rw [T_difference hr', coeff_add, finsetSum_coeff]
  refine add_pos_of_nonneg_of_pos (T_nn hr' s 0 ht _) ?_
  exact sum_pos' (fun d _ => T_nn hr' s d hq _) ⟨r-1, mem_Ico.mpr (by omega),
    T_last_pos hr' hs hq hd⟩

theorem difference_degree (hr : 2 ≤ r) (hs : 0 < s) (hq : HasNonnegCoeffs q)
    (hd : q.natDegree = s) {b : ℝ[X]} (ht : HasNonnegCoeffs (q-b))
    (hb : b.natDegree ≤ s) : (T r (s+1) 0 q - T r s 0 b).natDegree = s := by
  have hr' : 0 < r := by omega
  refine le_antisymm ?_ (le_natDegree_of_ne_zero (difference_top hr hs hq hd ht).ne')
  rw [T_expand hr']
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw [coeff_sub, finsetSum_coeff, coeff_eq_zero_of_natDegree_lt
    ((T_upper hr' hb).trans_lt hk), sub_zero]
  exact sum_eq_zero (fun i hi => coeff_eq_zero_of_natDegree_lt
    ((T_upper (mem_range.mp hi) hd.le).trans_lt hk))

end Edge
