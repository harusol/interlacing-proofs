import SplineTN
import Mathlib.Data.Finset.Sort

noncomputable section
namespace Spline
open Matrix Finset
variable {R J : Type*} [CommRing R] [LinearOrder J] [Fintype J] {n : ℕ}
variable (A : Matrix (Fin n) J R) (B : Matrix J (Fin n) R)

omit [LinearOrder J] in
private theorem expand_det : (A * B).det = ∑ f : Fin n → J,
    (A.submatrix id f).det * ∏ i, B (f i) i := by
  simp only [Matrix.det_apply', Matrix.mul_apply, Matrix.submatrix_apply, id_eq,
    Fintype.prod_sum, Finset.prod_mul_distrib, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

omit [Fintype J] in
private theorem perm_of_image {s : Finset J} (h : s.card = n)
    (f : Fin n → J) (hf : univ.image f = s) :
    ∃ σ : Equiv.Perm (Fin n), (s.orderEmbOfFin h) ∘ σ = f := by
  have hu : (univ.image f).card = (univ : Finset (Fin n)).card := by simp [hf, h]
  have hi : Function.Injective f := by
    intro i k hik
    exact Finset.card_image_iff.mp hu (mem_univ i) (mem_univ k) hik
  have hx (i : Fin n) : ∃ j, s.orderEmbOfFin h j = f i := by
    change f i ∈ Set.range (s.orderEmbOfFin h)
    rw [Finset.range_orderEmbOfFin]
    exact Finset.mem_coe.mpr (hf ▸ mem_image_of_mem f (mem_univ i))
  choose g hg using hx
  have hin : Function.Injective g := by
    intro i k hik
    apply hi
    rw [← hg, ← hg, hik]
  exact ⟨Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hin, rfl⟩),
    funext hg⟩

private theorem fiber_det (s : Finset J) (h : s.card = n) :
    (∑ f : Fin n → J with univ.image f = s, (A.submatrix id f).det * ∏ i, B (f i) i) =
      (A.submatrix id (s.orderEmbOfFin h)).det * (B.submatrix (s.orderEmbOfFin h) id).det := by
  let e := s.orderEmbOfFin h
  rw [Matrix.det_apply' (B.submatrix _ _), Finset.mul_sum]
  symm
  apply Finset.sum_bij (fun (σ : Equiv.Perm (Fin n)) _ => e ∘ σ)
  · intro σ _
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    have hu : univ.image σ = univ := by
      ext x
      simp only [mem_image, mem_univ, true_and, iff_true]
      exact σ.surjective x
    rw [← Finset.image_image, hu]
    exact s.image_orderEmbOfFin_univ h
  · intro σ _ τ _ he
    exact Equiv.ext (fun i => e.injective (congrFun he i))
  · intro f hf
    obtain ⟨σ, hσ⟩ := perm_of_image h f (mem_filter.mp hf).2
    exact ⟨σ, mem_univ _, hσ⟩
  · intro σ _
    have he : (A.submatrix id (e ∘ σ)).det =
        (↑(↑(Equiv.Perm.sign σ) : ℤ) : R) * (A.submatrix id e).det :=
      Matrix.det_permute' σ (A.submatrix id e)
    rw [he, mul_comm _ (A.submatrix id e).det, mul_assoc]
    rfl

/-- Finite Cauchy–Binet. The same increasing enumeration is used on both sides. -/
theorem cauchyBinet : (A * B).det = ∑ s : Finset J, if h : s.card = n then
    (A.submatrix id (s.orderEmbOfFin h)).det * (B.submatrix (s.orderEmbOfFin h) id).det
    else 0 := by
  rw [expand_det, ← Finset.sum_fiberwise univ (fun f : Fin n → J => univ.image f)]
  apply Finset.sum_congr rfl
  intro s _
  split_ifs with h
  · exact fiber_det A B s h
  apply Finset.sum_eq_zero
  intro f hf
  have hn : ¬ Function.Injective f := by
    intro hin
    apply h
    rw [← (mem_filter.mp hf).2, Finset.card_image_of_injective _ hin]
    simp
  unfold Function.Injective at hn
  push Not at hn
  obtain ⟨i, j, he, hij⟩ := hn
  have hz : (A.submatrix id f).det = 0 := by
    apply Matrix.det_zero_of_column_eq hij
    intro k
    simp only [Matrix.submatrix_apply, he]
  rw [hz, zero_mul]

variable [LinearOrder R] [IsStrictOrderedRing R]
variable {I K : Type*} [LinearOrder I] [LinearOrder K]

theorem TN.mul {U : Matrix I J R} {V : Matrix J K R} (hu : TN U) (hv : TN V) : TN (U * V) := by
  intro d r c hr hc
  change 0 ≤ (U.submatrix r id * V.submatrix id c).det
  rw [cauchyBinet]
  apply Finset.sum_nonneg
  intro s _
  split_ifs with h
  · exact mul_nonneg (hu d r _ hr (s.orderEmbOfFin h).strictMono)
      (hv d _ c (s.orderEmbOfFin h).strictMono hc)
  · exact le_rfl

#print axioms cauchyBinet
#print axioms TN.mul
end Spline
