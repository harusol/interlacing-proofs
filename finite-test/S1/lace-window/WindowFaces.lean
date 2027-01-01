import WindowCriterion
import CombineCanonical

/-! The criterion from integer face counts, via the canonical carrier
transform. The three hypotheses hold for any triangulations of simplices. -/
noncomputable section
namespace LaceWindow
open Polynomial Spline Finset
variable {F : ℕ → List ℤ} {n : ℕ}

def count (F : ℕ → List ℤ) (m i : ℕ) : ℤ := (F m)[i]?.getD 0

structure FaceData (n : ℕ) (F : ℕ → List ℤ) : Prop where
  empty : ∀ m, m ≤ n → count F m 0 = 1
  facets : ∀ m, m ≤ n → count F m m ≠ 0
  euler : ∀ m, 0 < m → m ≤ n →
    ∑ i ∈ range (m+1), count F m i * (-1 : ℤ)^(m-i) = 0

def images (F : ℕ → List ℤ) (m j : ℕ) : ℚ[X] :=
  ((Combine.transform (Combine.recover F) m) (X^j)).map (Int.castRingHom ℚ)

theorem images_eq (F : ℕ → List ℤ) {m j : ℕ} (hj : j ≤ m) :
    images F m j = (Combine.row (Combine.recover F) m j).map (Int.castRingHom ℚ) := by
  rw [images, Combine.on_X _ hj]

theorem first_image (F : ℕ → List ℤ) (m : ℕ) :
    images F m 0 = ∑ i ∈ range (m+1),
      C (count F m i : ℚ) * X^i * (1-X)^(m-i) := by
  rw [images_eq _ (Nat.zero_le m), Combine.start (Combine.recover_totals F m) le_rfl]
  simp [LaceMinor.hPoly, count, Polynomial.map_sum, Polynomial.map_sub]

private theorem one_sub_X_bound : (1 - X : ℚ[X]).natDegree ≤ 1 := by
  exact (natDegree_sub_le _ _).trans (by simp)

private theorem FaceData.degree (h : FaceData n F) (m : ℕ) (hm : m ≤ n) (hp : 0 < m) :
    (images F m 0).natDegree < m := by
  have hd : (images F m 0).natDegree ≤ m := by
    rw [first_image]
    apply natDegree_sum_le_of_forall_le
    intro i hi
    have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
    apply natDegree_mul_le.trans
    have hp' : ((1-X : ℚ[X])^(m-i)).natDegree ≤ m-i := by
      apply natDegree_pow_le.trans
      simpa using Nat.mul_le_mul_left (m-i) one_sub_X_bound
    have hi'' := natDegree_C_mul_le (count F m i : ℚ) (X^i)
    rw [natDegree_X_pow] at hi''
    omega
  have hz : (images F m 0).coeff m = 0 := by
    rw [first_image, finset_sum_coeff]
    have hq : ∑ i ∈ range (m+1), (count F m i : ℚ) * (-1 : ℚ)^(m-i) = 0 := by
      exact_mod_cast h.euler m hp hm
    refine Eq.trans (Finset.sum_congr rfl ?_) hq
    intro i hi
    rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul', if_pos (Nat.le_of_lt_succ (mem_range.mp hi))]
    have e := coeff_pow_of_natDegree_le (m := m-i) one_sub_X_bound
    simpa [coeff_sub, coeff_one] using congrArg (fun z => (count F m i : ℚ) * z) e
  rcases hd.eq_or_lt with e|e
  · have hz' : (images F m 0).coeff (images F m 0).natDegree = 0 := by rw [e, hz]
    rw [coeff_natDegree, leadingCoeff_eq_zero] at hz'
    rw [hz', natDegree_zero] at e
    omega
  · exact e

theorem FaceData.data (h : FaceData n F) : Data n (images F) := by
  constructor
  · simp [first_image, h.empty 0 (Nat.zero_le _)]
  · intro m hm
    rw [coeff_zero_eq_eval_zero, first_image, eval_finset_sum, sum_eq_single_of_mem 0
      (mem_range.mpr (by omega))]
    · simp [h.empty m hm]
    · intro i _ hi
      simp [zero_pow hi]
  · intro m hm
    exact Nat.le_of_lt_succ (h.degree (m+1) hm (by omega))
  · intro m hm
    rw [first_image, eval_finset_sum, sum_eq_single_of_mem m (mem_range.mpr (by omega))]
    · simpa using h.facets m hm
    intro i hi hne
    have := mem_range.mp hi
    simp [zero_pow (show m-i ≠ 0 by omega)]
  · intro m hm j hj
    rw [images_eq F (Nat.succ_le_succ hj), images_eq F (by omega : j ≤ m+1), images_eq F hj,
      ← Polynomial.map_sub, Combine.diff (Combine.recover_tri F n) hm (Nat.lt_succ_of_le hj)]
    simp [Polynomial.map_sub]

/-- Necessary and sufficient directly on the monomial images recovered
from the restriction counts. No unknown polynomial table is an input. -/
theorem face_criterion (h : FaceData n F) (hn : 0 < n) :
    TN (Lace (rows (images F) n)) ↔ TN (window (images F) n) := criterion h.data hn

theorem face_through (h : FaceData n F) (hn : 0 < n) (d : ℕ) :
    Through d (Lace (rows (images F) n)) ↔ Through d (window (images F) n) :=
  through_iff h.data hn d

#print axioms face_criterion
#print axioms face_through
end LaceWindow
