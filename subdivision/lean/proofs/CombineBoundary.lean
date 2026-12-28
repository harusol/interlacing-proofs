import CombineLaw
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Polynomial.Degree.Domain

namespace Combine
open Polynomial LaceMinor
noncomputable section

/-- Face vector of the boundary of an (m+1)-vertex simplex, truncated
at size m. -/
def shell (m i : ℕ) : ℤ := if i ≤ m then ((m+1).choose i : ℤ) else 0

theorem shell_add (m : ℕ) : shell m + pre (m+1) (m+1) = pre (m+1) 0 := by
  funext i
  by_cases hi : i ≤ m
  · simp [shell, pre, hi, show ¬ m+1 ≤ i by omega]
  by_cases he : i = m+1
  · subst i; simp [shell, pre]
  · rw [Pi.add_apply, pre_above (by omega) (by omega), pre_above (by omega) (by omega)]
    simp [shell, hi]

theorem shellH (m : ℕ) : sumH m (shell m) = ∑ j ∈ Finset.range (m+1), (X:ℤ[X])^j := by
  have h := congrArg (sumH (m+1)) (shell_add m)
  rw [sumH_add, top_pre, monomial_pre _ _ (by omega), pow_zero,
      raiseH _ _ (by simp [shell])] at h
  apply mul_left_cancel₀ (show (X:ℤ[X])-1 ≠ 0 by simpa using X_sub_C_ne_zero (1:ℤ))
  rw [mul_geom_sum, ← neg_sub, neg_mul, eq_sub_of_add_eq h, neg_sub]

theorem shell_rows (A : Counts) (m : ℕ) :
    imageH A m (shell m) = ∑ j ∈ Finset.range (m+1), row A m j := by
  rw [← law, shellH, map_sum]
  exact Finset.sum_congr rfl fun _ hj => on_X A (Nat.le_of_lt_succ (Finset.mem_range.mp hj))

theorem prefix_diff {A : Counts} {n m : ℕ} (ht : Tri A n) (hm : m+1 ≤ n)
    (j : ℕ) (hj : j ≤ m+1) :
    row A (m+1) j = row A (m+1) 0 + (X-1) * ∑ i ∈ Finset.range j, row A m i := by
  induction j with
  | zero => simp
  | succ j ih =>
    have d := diff ht hm (show j < m+1 by omega)
    rw [Nat.add_sub_cancel] at d
    rw [sub_eq_iff_eq_add.mp d, ih (by omega), Finset.sum_range_succ]
    ring

/-- The full theta recurrence. The two count premises identify the
restriction and its boundary, the latter at rank m, not m+1. -/
theorem theta_rec {A : Counts} {F : ℕ → List ℤ} {n m : ℕ} (ht : Tri A n)
    (hf : Totals A F n) (hm : m+1 ≤ n) (b : List ℤ)
    (hb : ∀ i ≤ m, b[i]?.getD 0 = refineF A m (shell m) i) (j : ℕ) (hj : j ≤ m+1) :
    row A (m+1) j = (hPoly (m+1) (F (m+1)) - hPoly m b) +
      X * (∑ i ∈ Finset.range j, row A m i) + ∑ i ∈ Finset.Ico j (m+1), row A m i := by
  have he : hPoly m b = imageH A m (shell m) := by
    rw [← sumH_list]; exact sumH_congr hb
  rw [prefix_diff ht hm j hj, start hf hm, he, shell_rows,
    ← Finset.sum_range_add_sum_Ico _ hj]
  ring

#print axioms theta_rec
end
end Combine
