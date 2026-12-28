import CombineRec
import Mathlib.Algebra.Module.BigOperators

namespace Combine
open Polynomial LaceMinor
noncomputable section

def transform (A : Counts) (m : ℕ) : ℤ[X] →ₗ[ℤ] ℤ[X] :=
  ∑ j ∈ Finset.range (m+1), (lcoeff ℤ j).smulRight (row A m j)

theorem apply_transform (A : Counts) (m : ℕ) (p : ℤ[X]) :
    transform A m p = ∑ j ∈ Finset.range (m+1), p.coeff j • row A m j := by
  unfold transform
  generalize Finset.range (m+1) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    rfl

theorem on_X (A : Counts) {m j : ℕ} (hj : j ≤ m) : transform A m (X^j) = row A m j := by
  rw [apply_transform]
  simp [coeff_X_pow, ite_smul, Nat.lt_succ_of_le hj]

theorem ext_pre {m : ℕ} (L : (ℕ → ℤ) →+ ℤ[X])
    (h0 : ∀ f, (∀ i ≤ m, f i = 0) → L f = 0)
    (hpre : ∀ j ≤ m, L (pre m j) = 0) (f : ℕ → ℤ) : L f = 0 := by
  suffices ∀ k ≤ m+1, ∀ g : ℕ → ℤ, (∀ i < k, g i = 0) → L g = 0 from
    this 0 (by omega) f (by simp)
  intro k hk
  induction hk using Nat.decreasingInduction with
  | self => exact fun g hg => h0 g (fun i hi => hg i (by omega))
  | of_succ k hk ih =>
    intro g hg
    have hp := hpre k (by omega)
    have hz : L (g - g k • pre m k) = 0 := by
      apply ih
      intro i hi
      by_cases he : k = i
      · subst i; simp [pre]
      · simp [hg i (by omega), pre, show ¬ k ≤ i by omega]
    rw [map_sub, map_zsmul, hp, zsmul_zero, sub_zero] at hz
    exact hz

theorem law (A : Counts) (m : ℕ) (f : ℕ → ℤ) :
    transform A m (sumH m f) = imageH A m f := by
  let L : (ℕ → ℤ) →+ ℤ[X] :=
    { toFun := fun g => transform A m (sumH m g) - imageH A m g
      map_zero' := by simp [sumH, imageH, refineF]
      map_add' := by
        intro g h
        rw [sumH_add, map_add, imageH_add]
        ring }
  apply sub_eq_zero.mp
  change L f = 0
  apply ext_pre (m := m)
  · intro g hg
    have hs : sumH m g = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rw [hg i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)), zero_smul]
    have hf : refineF A m g = 0 := by
      funext i
      apply Finset.sum_eq_zero
      intro s h
      rw [hg s (Nat.le_of_lt_succ (Finset.mem_range.mp h)), zero_mul]
    change transform A m (sumH m g) - imageH A m g = 0
    rw [hs, map_zero, imageH, hf]
    simp [sumH]
  · intro j hj
    change transform A m (sumH m (pre m j)) - row A m j = 0
    rw [monomial_pre m j hj, on_X A hj, sub_self]

theorem coefficients (A : Counts) (m : ℕ) (f : ℕ → ℤ) :
    imageH A m f = ∑ j ∈ Finset.range (m+1), (sumH m f).coeff j • row A m j := by
  rw [← law, apply_transform]

#print axioms coefficients
end
end Combine
