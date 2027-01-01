import WindowCut
import Mathlib.Data.Int.Interval

/-! Gluing along an overlap whose sets of at most d columns are independent, with no
polynomial, periodicity or nonzero-minor hypothesis on the panels. -/
noncomputable section
namespace LaceWindow
open Matrix Finset
variable {A : Matrix ℤ ℤ ℚ} {s t L H : ℤ} {d : ℕ}

/-- The common rows [s,t) vanish off [L,H]. The kernel on the shared
columns must contain no nonzero vector supported on at most d coordinates. -/
structure Overlap (A : Matrix ℤ ℤ ℚ) (s t L H : ℤ) (d : ℕ) : Prop where
  ordered : s ≤ t
  upper : ∀ i, i < t → ∀ j, H < j → A i j = 0
  lower : ∀ i, s ≤ i → ∀ j, j < L → A i j = 0
  independent : ∀ (S : Finset ℤ), S.card ≤ d → ∀ z : ℤ → ℚ,
    (∀ j, j ∉ S → z j = 0) → (∀ i, s ≤ i → i < t → ∑ j ∈ Icc L H, A i j * z j = 0) →
    ∀ j, L ≤ j → j ≤ H → z j = 0

def OnRows (A : Matrix ℤ ℤ ℚ) (d : ℕ) (p : ℤ → Prop) : Prop :=
  ∀ m, m ≤ d → ∀ r c : Fin m → ℤ, StrictMono r → StrictMono c →
    (∀ i, p (r i)) → 0 ≤ (A.submatrix r c).det

private def Overlap.cut (o : Overlap A s t L H d) {x y : ℤ}
    (hx : x < s) (hy : t ≤ y) : Cut A x y d where
  lo := L
  hi := H
  left := o.upper x (hx.trans_le o.ordered)
  right := o.lower y (o.ordered.trans hy)
  sides i := (lt_or_ge i t).imp (o.upper i) (fun h => o.lower i (o.ordered.trans h))
  full := by
    intro m hm c hc z hz k hk hk'
    let w := fun j : ℤ => ∑ u, if c u = j then z u else 0
    have hw (i) (hi : s ≤ i) (hi' : i < t) : ∑ j ∈ Icc L H, A i j * w j = 0 := by
      simp only [w,Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Eq.trans ?_ (hz i (hx.trans_le hi) (hi'.trans_le hy))
      refine Finset.sum_congr rfl fun u _ => ?_
      simp only [mul_ite,mul_zero,Finset.sum_ite_eq,mem_Icc]
      split_ifs with h
      · rfl
      rcases not_and_or.mp h with h|h
      · rw [o.lower i hi _ (lt_of_not_ge h),zero_mul]
      · rw [o.upper i hi' _ (lt_of_not_ge h),zero_mul]
    let S : Finset ℤ := univ.image c
    have card : S.card ≤ d := by
      have he : S.card ≤ (univ : Finset (Fin m)).card := Finset.card_image_le
      exact he.trans (by simpa using hm)
    have supp (j : ℤ) (hj : j ∉ S) : w j = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hne : c i ≠ j := fun e => hj (Finset.mem_image.mpr ⟨i,hi,e⟩)
      exact if_neg hne
    have he := o.independent S card w supp hw _ hk hk'
    simpa [w,hc.injective.eq_iff] using he

/-- Either overlap can be empty. Finite panels may be extended by zero
rows and columns. All minor orders up to d are preserved. -/
theorem glue (o : Overlap A s t L H d) :
    Through d A ↔ OnRows A d (· < t) ∧ OnRows A d (s ≤ ·) := by
  constructor
  · intro h
    exact ⟨fun m hm r c hr hc _ => h m hm r c hr hc,
      fun m hm r c hr hc _ => h m hm r c hr hc⟩
  rintro ⟨ha,hb⟩
  by_cases hd : d = 0
  · intro m hm
    have : m = 0 := by omega
    subst m; intro r c _ _; simp
  apply local_to_global
  · intro x y _
    by_cases h : y < t ∨ s ≤ x
    · right
      intro m hm r c hr hc h0 hl
      rcases h with h|h
      · apply ha _ hm r c hr hc
        intro i
        exact (hr.monotone (Fin.le_last i)).trans_lt (hl.trans_lt h)
      · apply hb _ hm r c hr hc
        intro i
        exact (h.trans_eq h0.symm).trans (hr.monotone (Fin.zero_le i))
    left
    exact ⟨o.cut (by omega) (by omega)⟩
  · intro i j
    have mono (a : ℤ) : StrictMono (fun _ : Fin 1 => a) := by intro u v huv; omega
    have h : 0 ≤ (A.submatrix (fun _ : Fin 1 => i) (fun _ => j)).det := by
      rcases lt_or_ge i t with h|h
      · exact ha _ (by omega) _ _ (mono i) (mono j) (fun _ => h)
      · exact hb _ (by omega) _ _ (mono i) (mono j) (fun _ => o.ordered.trans h)
    rwa [det_fin_one] at h

#print axioms glue
end LaceWindow
