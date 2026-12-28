import LaceMinor

namespace Combine
open Polynomial LaceMinor
noncomputable section

/-- Carrier counts indexed by old size and new size. -/
abbrev Counts := ℕ → ℕ → ℤ

def term (m i : ℕ) : ℤ[X] := X^i * (1-X)^(m-i)

def sumH (m : ℕ) (f : ℕ → ℤ) : ℤ[X] :=
  ∑ i ∈ Finset.range (m+1), f i • term m i

theorem sumH_list (m : ℕ) (f : List ℤ) :
    sumH m (fun i => f[i]?.getD 0) = hPoly m f := by
  apply Finset.sum_congr rfl
  intro i _
  rw [term,mul_assoc]
  exact Polynomial.smul_eq_C_mul _

theorem raiseH (m : ℕ) (f : ℕ → ℤ) (hf : f (m+1) = 0) :
    sumH (m+1) f = (1-X) * sumH m f := by
  unfold sumH
  rw [Finset.sum_range_succ, hf, zero_smul, add_zero, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have h := Finset.mem_range.mp hi
  simp only [term, show m+1-i = m-i+1 by omega, pow_succ, zsmul_eq_mul]
  ring

theorem sumH_congr {m : ℕ} {f g : ℕ → ℤ} (h : ∀ i ≤ m, f i = g i) :
    sumH m f = sumH m g := by
  apply Finset.sum_congr rfl
  intro i hi
  rw [h i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]

theorem sumH_add (m : ℕ) (f g : ℕ → ℤ) :
    sumH m (f+g) = sumH m f + sumH m g := by
  simp only [sumH, Pi.add_apply, add_smul, Finset.sum_add_distrib]

def pre (m j s : ℕ) : ℤ := if j ≤ s then ((m-j).choose (s-j) : ℤ) else 0

theorem pre_above {m j s : ℕ} (hj : j ≤ m) (hs : m < s) : pre m j s = 0 := by
  rw [pre, if_pos (by omega), Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]

theorem pascal {m j : ℕ} (hj : j ≤ m) :
    pre (m+1) j = pre (m+1) (j+1) + pre m j := by
  funext s
  simp only [pre, Pi.add_apply]
  by_cases h : j < s
  · rw [if_pos (by omega), if_pos (by omega), if_pos (by omega),
        show m+1-j = m-j+1 by omega, show s-j = s-(j+1)+1 by omega,
        show m+1-(j+1) = m-j by omega, Nat.choose_succ_succ, Nat.cast_add]
  · by_cases he : j = s
    · subst s; simp
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), add_zero]

theorem top_pre (m : ℕ) : sumH m (pre m m) = X^m := by
  unfold sumH
  rw [Finset.sum_range_succ, Finset.sum_eq_zero]
  · simp [term, pre]
  · intro i hi
    rw [pre, if_neg (Nat.not_le.mpr (Finset.mem_range.mp hi)), zero_smul]

theorem monomial_pre (m j : ℕ) (hj : j ≤ m) : sumH m (pre m j) = X^j := by
  induction m generalizing j with
  | zero => exact (show j = 0 by omega) ▸ top_pre 0
  | succ m ih =>
    induction hj using Nat.decreasingInduction with
    | self => exact top_pre _
    | of_succ j hj' h =>
      rw [pascal (by omega), sumH_add, h, raiseH _ _ (pre_above (by omega) (by omega)),
        ih j (by omega), pow_succ]
      ring

#print axioms monomial_pre
end
end Combine
