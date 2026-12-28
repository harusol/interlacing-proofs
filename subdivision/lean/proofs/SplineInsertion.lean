import SplineProduct
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

noncomputable section
namespace Spline
open Matrix Finset
variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
variable {I J : Type*} [LinearOrder I] [LinearOrder J]

/-- Nonzero entries in increasing columns have no strict row inversion. -/
theorem TN.of_noncrossing (A : Matrix I J R) (ha : ∀ i j, 0 ≤ A i j)
    (hn : ∀ i i' j j', j < j' → A i j ≠ 0 → A i' j' ≠ 0 → i ≤ i') : TN A := by
  intro n r c hr hc
  rw [Matrix.det_apply']
  apply Finset.sum_nonneg
  intro σ _
  by_cases hz : ∃ i, A (r (σ i)) (c i) = 0
  · obtain ⟨i, hi⟩ := hz
    have he : (∏ t, A.submatrix r c (σ t) t) = 0 :=
      Finset.prod_eq_zero (mem_univ i) hi
    rw [he, mul_zero]
  push Not at hz
  have hs : StrictMono σ := by
    intro i j hij
    have hle := hr.le_iff_le.mp (hn _ _ _ _ (hc hij) (hz i) (hz j))
    exact lt_of_le_of_ne hle (σ.injective.ne hij.ne)
  have he : σ = 1 := by
    apply Equiv.ext
    intro i
    change σ i = i
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      obtain ⟨j, hj⟩ := σ.surjective i
      rcases lt_trichotomy j i with h | h | h
      · exact False.elim (h.ne ((ih j h).symm.trans hj))
      · rwa [h] at hj
      · have ht := hs h
        rw [hj] at ht
        exact False.elim ((hs ht).ne (ih _ ht))
  rw [he]
  simp only [map_one, Units.val_one, Int.cast_one, one_mul]
  exact Finset.prod_nonneg (fun i _ => ha _ _)

def Insertion (A : Matrix ℤ ℤ R) : Prop :=
  (∀ i j, 0 ≤ A i j) ∧ ∀ i j, A i j ≠ 0 → i = j ∨ i = j+1

theorem Insertion.tn {A : Matrix ℤ ℤ R} (h : Insertion A) : TN A := by
  apply TN.of_noncrossing A h.1
  intro i i' j j' hj ha hb
  have := h.2 i j ha
  have := h.2 i' j' hb
  omega

#print axioms Insertion.tn
end Spline
