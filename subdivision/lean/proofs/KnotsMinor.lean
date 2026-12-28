import SplineInsertion

noncomputable section
namespace Spline.Knots
open Matrix Finset
variable {R I J : Type*} [CommRing R] [LinearOrder I] [LinearOrder J]

/-- Weak separation of the column supports allows ties in their boundary rows. -/
def Separated (A : Matrix I J R) : Prop :=
  ∀ i i' j j', j < j' → A i j ≠ 0 → A i' j' ≠ 0 → i ≤ i'

variable {A : Matrix I J R} {n : ℕ} {r : Fin n → I} {c : Fin n → J}

theorem Separated.matching_zero (h : Separated A) (hr : StrictMono r) (hc : StrictMono c)
    (σ : Equiv.Perm (Fin n)) (hne : σ ≠ 1) :
    (∏ i, A.submatrix r c (σ i) i) = 0 := by
  by_cases hz : ∃ i, A (r (σ i)) (c i) = 0
  · obtain ⟨i, hi⟩ := hz
    exact prod_eq_zero (mem_univ i) hi
  push Not at hz
  have hs : StrictMono σ := by
    intro i j hij
    exact lt_of_le_of_ne (hr.le_iff_le.mp (h _ _ _ _ (hc hij) (hz i) (hz j)))
      (σ.injective.ne hij.ne)
  exfalso
  apply hne
  ext i : 1
  change σ i = i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    obtain ⟨j, hj⟩ := σ.surjective i
    rcases lt_trichotomy j i with hji | rfl | hij
    · exact False.elim (hji.ne ((ih j hji).symm.trans hj))
    · exact hj
    · have ht := hs hij
      rw [hj] at ht
      exact False.elim ((hs ht).ne (ih _ ht))

theorem Separated.minor (h : Separated A) (hr : StrictMono r) (hc : StrictMono c) :
    (A.submatrix r c).det = ∏ i, A (r i) (c i) := by
  rw [Matrix.det_apply', sum_eq_single_of_mem 1 (mem_univ _)]
  · simp
  · intro σ _ hne
    rw [h.matching_zero hr hc σ hne, mul_zero]

theorem Separated.tn [LinearOrder R] [IsStrictOrderedRing R] (h : Separated A)
    (ha : ∀ i j, 0 ≤ A i j) : TN A := by
  intro k f g hf hg
  rw [h.minor hf hg]
  exact prod_nonneg fun _ _ => ha _ _

#print axioms Separated.minor
#print axioms Separated.tn
end Spline.Knots
