import SplineInsertion

noncomputable section
namespace Spline
open Matrix Finset
variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

def insertStep (U T : Matrix ℤ ℤ R) : Matrix ℤ ℤ R := fun i k =>
  U i i * T i k + U i (i-1) * T (i-1) k

theorem Insertion.step {U : Matrix ℤ ℤ R} (hu : Insertion U) {T : Matrix ℤ ℤ R}
    (ht : TN T) : TN (insertStep U T) := by
  apply hu.tn.localProduct ht
  intro i k
  refine ⟨{i, i-1}, ?_, ?_⟩
  · intro j hj
    have hz : U i j = 0 := by
      by_contra h
      have := hu.2 i j h
      simp only [mem_insert, mem_singleton] at hj
      omega
    rw [hz, zero_mul]
  · rw [sum_insert (by simp only [mem_singleton]; omega), sum_singleton]
    rfl

/-- Finite insertion products, with the last insertion acting on the left. -/
inductive Chain : Matrix ℤ ℤ R → Prop
  | start : Chain 1
  | step {U T : Matrix ℤ ℤ R} : Insertion U → Chain T → Chain (insertStep U T)

theorem Chain.tn {T : Matrix ℤ ℤ R} (h : Chain T) : TN T := by
  induction h with
  | start =>
    apply Insertion.tn
    constructor
    · intro i j
      rw [Matrix.one_apply]
      split <;> simp
    · intro i j hij
      exact Or.inl (by by_contra h; simp [h] at hij)
  | step hu _ ih => exact hu.step ih

/-- A finite window can be obtained by order-preserving relabeling of rows
and columns of a finite insertion chain and a common nonnegative scaling.
This condition uses only entries, not determinants. -/
def LocalRefinement (A : Matrix ℤ ℤ R) : Prop :=
  ∀ (n : ℕ) (r c : Fin n → ℤ), StrictMono r → StrictMono c →
    ∃ (T : Matrix ℤ ℤ R) (f g : Fin n → ℤ) (s : R),
      Chain T ∧ StrictMono f ∧ StrictMono g ∧ 0 ≤ s ∧
      ∀ i j, A (r i) (c j) = s * T (f i) (g j)

theorem LocalRefinement.tn {A : Matrix ℤ ℤ R} (h : LocalRefinement A) : TN A := by
  intro n r c hr hc
  obtain ⟨T, f, g, s, ht, hf, hg, hs, he⟩ := h n r c hr hc
  have heq : A.submatrix r c = s • T.submatrix f g := by
    ext i j
    exact he i j
  rw [heq, det_smul]
  exact mul_nonneg (pow_nonneg hs _) (ht.tn n f g hf hg)

#print axioms LocalRefinement.tn
end Spline
