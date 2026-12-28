import KnotsInsert
import SplineLace

noncomputable section
namespace Spline.Knots
open Matrix Finset
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

def data (J : ℤ → R → ℕ → R) (g : ℤ → R) (n : ℕ) : Matrix ℤ ℤ R :=
  fun j l => basis (J l) g n j

theorem tn_drop (J : ℤ → R → ℕ → R) {g : ℤ → R} (hg : Monotone g) (p : ℤ) (n : ℕ)
    (ht : TN (data J g n)) : TN (data J (drop g p) n) := by
  let U := step (drop g p) n (g p)
  have hu : TN Uᵀ := by
    intro k r c hr hc
    rw [← Matrix.transpose_submatrix, det_transpose]
    exact (isInsertion _ _ _).tn _ _ _ hc hr
  apply hu.localProduct ht
  intro i l
  refine ⟨{i,i+1}, ?_, ?_⟩
  · intro j hj
    simp only [mem_insert, mem_singleton, not_or] at hj
    simp [U, step, hj]
  · rw [sum_insert (by simp), sum_singleton]
    simpa [U, step, data] using insert_basis (J l) g hg p i n

theorem approx (J : ℤ → R → ℕ → R) (n : ℕ) (a b : ℤ) {g : ℤ → R}
    (hg : Monotone g) (ht : TN (data J g n)) (t : ℤ → ℤ) (hs : StrictMono t)
    (ha : a ≤ t a) : ∃ u, TN (data J u n) ∧ ∀ i, a ≤ i → i ≤ b → u i = g (t i) := by
  have gap (i j : ℤ) (h : i ≤ j) : t i - i ≤ t j - j := by
    induction j, h using Int.le_induction with
    | base => exact le_rfl
    | succ j _ ih => have := hs (show j < j+1 by omega); omega
  by_cases h : ∃ p, a ≤ p ∧ p ≤ b ∧ p < t p
  · obtain ⟨p, hp, hb, hpt⟩ := h
    -- Delete a missing value, chosen immediately before the first gap.
    have ex : ∃ k : ℕ, a + k ≤ b ∧ a + k < t (a + k) := by
      refine ⟨(p-a).toNat, ?_⟩
      rwa [show a + ↑(p-a).toNat = p by omega, and_iff_right hb]
    let d := a + (Nat.find ex : ℤ)
    have hd : d ≤ b ∧ d < t d := Nat.find_spec ex
    have lo (i : ℤ) (hi : i < d) (hai : a ≤ i) : t i = i := by
      have hn := Nat.find_min ex (show (i-a).toNat < Nat.find ex by unfold d at hi; omega)
      rw [show a + ↑(i-a).toNat = i by omega] at hn
      have := gap a i hai
      omega
    let w := fun i => if i < d then i else t i - 1
    have hw : StrictMono w := by
      intro i j hij
      have := hs hij
      have gt (x : ℤ) (hx : d ≤ x) : x < t x := by have := gap d x hx; omega
      unfold w
      split_ifs <;> first | omega | have := gt j (by omega); omega
    have hw0 : a ≤ w a := by
      unfold w
      split
      · exact le_rfl
      have := gap d a (by omega)
      omega
    obtain ⟨u, hu, he⟩ := approx J n a b (drop_mono g d hg) (tn_drop J hg d n ht) w hw hw0
    refine ⟨u,hu,fun i hi hib => ?_⟩
    rw [he i hi hib, drop]
    by_cases hid : i < d
    · simp [w, hid, lo i hid hi]
    · have := hs.monotone (show d ≤ i by omega)
      rw [show w i = t i - 1 by simp [w, hid], if_neg (by omega), sub_add_cancel]
  refine ⟨g,ht,fun i hi hib => ?_⟩
  have := gap a i hi
  have hn : ¬ i < t i := fun hti => h ⟨i,hi,hib,hti⟩
  rw [show t i = i by omega]
termination_by (t b - b).toNat
decreasing_by
  have := gap d b hd.1
  rw [if_neg hd.1.not_gt]
  omega

#print axioms approx
end Spline.Knots
