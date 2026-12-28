import TNProductWindow

noncomputable section
namespace Spline.Grid
open Finset
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

theorem approximate (f : ℕ → ℕ → R) (m N : ℕ) {g t : ℕ → ℕ}
    (hg : StrictMono g) (ht : TN (rows f g m)) (hs : StrictMono t) :
    ∃ u, TN (rows f u m) ∧ ∀ i ≤ N, u i = g (t i) := by
  by_cases h : ∃ p, p ≤ N ∧ p < t p
  · let p := Nat.find h
    have hp : p ≤ N ∧ p < t p := Nat.find_spec h
    have hi (i : ℕ) : i ≤ t i := hs.id_le i
    have hl (i : ℕ) (hi' : i < p) : t i = i := by
      have hh : ¬(i ≤ N ∧ i < t i) := Nat.find_min h hi'
      have := hi i
      omega
    let v := fun i => if i < p then i else t i - 1
    have hv : StrictMono v := by
      intro i j hij
      have hij' : t i < t j := hs hij
      dsimp only [v]
      split_ifs with h1 h2
      · exact hij
      · have ha : t p ≤ t j := hs.monotone (by omega)
        omega
      · omega
      · have ha : t p ≤ t i := hs.monotone (by omega)
        omega
    have he (i : ℕ) : skip p (v i) = t i := by
      by_cases hip : i < p
      · simp [skip, v, hip, hl i hip]
      have := hs.monotone (show p ≤ i by omega)
      rw [skip, show v i = t i - 1 by simp [v, hip]]
      split <;> omega
    have hm : StrictMono (g ∘ skip p) := hg.comp (by
      intro i j hij
      unfold skip
      split_ifs <;> omega)
    obtain ⟨u, hu, heq⟩ := approximate f m N hm (tn_skip f hg m p ht) hv
    exact ⟨u, hu, fun i hle => by rw [heq i hle, Function.comp_apply, he]⟩
  · refine ⟨g, ht, fun i hi => ?_⟩
    have : i ≤ t i := hs.id_le i
    have hn : ¬ i < t i := fun hlt => h ⟨i, hi, hlt⟩
    rw [show t i = i by omega]
termination_by t N
decreasing_by
  have hpn : t p ≤ t N := hs.monotone hp.1
  change (if N < p then N else t N - 1) < t N
  split <;> omega

theorem tn_grid (f : ℕ → ℕ → R) (m : ℕ) (ht : TN (rows f id m))
    {t : ℕ → ℕ} (hs : StrictMono t) : TN (rows f t m) := by
  intro n r c hr hc
  let N := (univ.sup r) + m
  obtain ⟨u, hu, he⟩ := approximate f m N strictMono_id ht hs
  have hw (i : Fin n) : win t m (r i) = win u m (r i) := by
    apply Finset.image_congr
    intro j hj
    exact (he j ((mem_Icc.mp hj).2.trans (Nat.add_le_add_right (le_sup (mem_univ i)) m))).symm
  have hh : (rows f t m).submatrix r c = (rows f u m).submatrix r c := by
    ext i j
    simp only [Matrix.submatrix_apply, rows, hw]
  rw [hh]
  exact hu n r c hr hc

#print axioms tn_grid
end Spline.Grid
