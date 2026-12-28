import StripDefs
import Mathlib.LinearAlgebra.Matrix.Block

namespace Strip
open Matrix Finset Spline

/-- A matching of sorted block labels forces pointwise agreement. -/
private theorem labels_le {n : ℕ} {f g : Fin n → ℤ} (hf : Monotone f) (hg : Monotone g)
    (σ : Equiv.Perm (Fin n)) (h : ∀ i, f (σ i) = g i) (i : Fin n) : f i ≤ g i := by
  by_contra! hlt
  have hmap : Set.MapsTo σ ↑(Iic i) ↑(Iio i) := by
    intro j hj
    apply mem_Iio.mpr
    exact lt_of_not_ge (fun hle => not_le_of_gt hlt
      ((hf hle).trans ((h j).le.trans (hg (mem_Iic.mp hj)))))
  have hcard := card_le_card_of_injOn σ hmap σ.injective.injOn
  rw [Fin.card_Iic, Fin.card_Iio] at hcard
  omega

private theorem labels_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℚ} {f g : Fin n → ℤ}
    (hf : Monotone f) (hg : Monotone g) (hz : ∀ i j, f i ≠ g j → A i j = 0)
    (hd : A.det ≠ 0) (i : Fin n) : f i = g i := by
  rw [det_apply'] at hd
  obtain ⟨σ, _, hσ⟩ := exists_ne_zero_of_sum_ne_zero hd
  have he : ∀ j, f (σ j) = g j := fun j => by
    by_contra h
    exact (prod_ne_zero_iff.mp (right_ne_zero_of_mul hσ) j (mem_univ _)) (hz _ _ h)
  exact le_antisymm (labels_le hf hg σ he i)
    (labels_le hg hf σ.symm (fun j => by rw [← he, σ.apply_symm_apply]) i)

/-- For a matrix supported on ordered blocks, it suffices to probe minors within
one block at a time. A nonvanishing minor has the same block labels on both axes. -/
theorem tn_of_blocks {A : Matrix ℤ ℤ ℚ} {f g : ℤ → ℤ} (hf : Monotone f) (hg : Monotone g)
    (hz : ∀ i j, f i ≠ g j → A i j = 0)
    (hl : ∀ (k : ℤ) (n : ℕ) (r c : Fin n → ℤ), StrictMono r → StrictMono c →
      (∀ i, f (r i) = k) → (∀ j, g (c j) = k) → 0 ≤ (A.submatrix r c).det) : TN A := by
  intro n r c hr hc
  by_cases h : (A.submatrix r c).det = 0
  · exact h.ge
  let b := f ∘ r
  have he : ∀ i, b i = g (c i) := labels_eq (hf.comp hr.monotone) (hg.comp hc.monotone)
    (fun i j => hz (r i) (c j)) h
  have ht : (A.submatrix r c).BlockTriangular b := by
    intro i j hj
    apply hz
    exact (he j ▸ hj : g (c j) < b i).ne'
  rw [ht.det]
  apply prod_nonneg
  intro k _
  let e := Fintype.orderIsoFinOfCardEq {i // b i = k} rfl
  let u := fun i => (e i).val
  have hu : StrictMono u := fun _ _ hij => e.strictMono hij
  rw [← det_submatrix_equiv_self e.toEquiv]
  exact hl k _ (r ∘ u) (c ∘ u) (hr.comp hu) (hc.comp hu) (fun i => (e i).property)
    (fun i => (he (u i)).symm.trans (e i).property)

end Strip
