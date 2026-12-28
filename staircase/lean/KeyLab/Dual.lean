import KeyLab.Pairing
import KeyLab.Code

/-!
The dual staircase for a permutation. A dominant complement has a product
formula. Passing to it along a path of right descents leaves only a short word
of isobaric operators. This avoids a Schubert or Grothendieck formula.
-/
namespace KeyLab
noncomputable section
open MvPolynomial Finset

def dual (p : ℕ) {n : ℕ} {w : Perm} (hw : InRank n w) :=
  act (expression hw).reverse (stairShape n p)

theorem dual_pairing {n : ℕ} {w : Perm} (hw : InRank n w) (p k : ℕ) :
    normalizer n * P n (expression hw) k = W n 0 (dual p hw * seed n k) :=
  pairing (expression_valid hw) _ _

theorem dual_down {n i : ℕ} {w : Perm} (hw : InRank n w) (hi : i+1 < n)
    (hd : w (i+1) < w i) (p : ℕ) :
    dual p hw = D i (dual p (hw.rightStep hi)) := by
  let b := (expression (hw.rightStep hi)).reverse
  have hb : perm b = (right i w).symm := by rw [show b = _ from rfl, perm_reverse, expression_perm]
  have hr : Reduced (i::b) := by
    rw [Reduced, hb]
    refine ⟨reduced_reverse (expression_reduced _), ?_⟩
    rw [Ascent, Equiv.symm_symm, right_apply, right_apply, s_left, s_right]
    exact hd
  have he : perm (expression hw).reverse = perm (i::b) := by
    rw [perm_reverse, expression_perm, perm_cons, hb, right_symm, left_left]
  rw [dual, act_unique (reduced_reverse (expression_reduced hw)) hr he, act]
  rfl

lemma cell_invariant {i j : ℕ} (h : j ≠ i) (h' : j ≠ i+1) (p d : ℕ) :
    σ i (cell p j d) = cell p j d := by
  simp only [cell, map_mul, map_pow, map_sub, map_one, rename_X, s_out h h']

lemma D_cell_pair {p d : ℕ} (hd : d < p) (i : ℕ) :
    D i (cell p i (d+1) * cell p (i+1) d) = cell p i d * cell p (i+1) d := by
  apply D_unique
  unfold cell
  simp only [map_mul, map_sub, map_pow, map_one, rename_X, s_left, s_right]
  rw [show p-d = p-(d+1)+1 by omega]
  simp only [pow_succ]
  ring

theorem D_shape {n i p : ℕ} {c b : ℕ → ℕ} (hi : i+1 < n)
    (hd : b i < p) (he : b i = b (i+1)) (h₁ : c i = b i + 1)
    (h₂ : ∀ j, j ≠ i → c j = b j) :
    D i (shape n p c) = shape n p b := by
  have hs : ∀ j, j ≠ i → j ≠ i+1 → σ i (cell p j (c j)) = cell p j (c j) :=
    fun j h h' => cell_invariant h h' _ _
  have ho : (∏ j ∈ ((range n).erase i).erase (i+1), cell p j (c j)) =
      ∏ j ∈ ((range n).erase i).erase (i+1), cell p j (b j) := by
    apply prod_congr rfl
    intro j hj
    rw [h₂ j (mem_erase.mp (mem_erase.mp hj).2).1]
  rw [shape, shape, pair_decomp hi, pair_decomp hi (fun j => cell p j (b j)),
    D_mul (pair_invariant (f := fun j => cell p j (c j)) hs), ho,
    h₁, h₂ (i+1) (by omega), ← he, D_cell_pair hd]

/-- A dominant complementary code determines the dual polynomial exactly. -/
theorem dual_dominant {n p : ℕ} {w : Perm} (hw : InRank n w) (hp : n-1 ≤ p)
    (hc : Dominant n w) : dual p hw = shape n p (code n w) := by
  induction len : invCount n w using Nat.strong_induction_on generalizing w with
  | h d ih =>
    by_cases he : w = Equiv.refl _
    · subst w
      have hnil := List.eq_nil_of_length_eq_zero ((expression_length hw).trans (invCount_id n))
      have hc' : code n (Equiv.refl _) = (fun i => n-1-i) := funext (code_id n)
      rw [dual, hnil, List.reverse_nil, act, hc']
      rfl
    obtain ⟨i, hi, hd, hm⟩ := first_descent hw he
    have hk := invCount_right_down hw hi hd
    have ht := ih (invCount n (right i w)) (by omega) (hw.rightStep hi) (hc.peel hi hd hm) rfl
    rw [dual_down hw hi hd, ht]
    have he' := le_antisymm (code_step_down hi hd) (hc i hi)
    have hl : code n w i < p := by
      rw [he']
      have h := later_bound n w (i+1) (w (i+1))
      unfold code
      omega
    apply D_shape hi hl he'
    · rw [code_right_fst hi hd, he']
    intro j hj
    by_cases hj' : j = i+1
    · subst j
      rw [code_right_snd hi hd, he']
    exact code_right_out hi hj hj' w

/-- Follow adjacent swaps on the RIGHT, stripping letters of a reduced word. -/
def follow (w : Perm) : Word → Perm
  | [] => w
  | i::b => follow (right i w) b

def Down (w : Perm) : Word → Prop
  | [] => True
  | i::b => w (i+1) < w i ∧ Down (right i w) b

lemma Down.rank {n : ℕ} {w : Perm} {b : Word} (h : Down w b) (hw : InRank n w) :
    InRank n (follow w b) := by
  induction b generalizing w with
  | nil => exact hw
  | cons i b ih =>
    rw [Down] at h
    exact ih h.2 (hw.rightStep (Descent.bound (w := w.symm) (i := i) h.1 hw.inv))

theorem dual_follow {n : ℕ} {w : Perm} {b : Word} (h : Down w b) (hw : InRank n w)
    (p : ℕ) : dual p hw = act b (dual p (h.rank hw)) := by
  induction b generalizing w with
  | nil => rfl
  | cons i b ih =>
    have h₁ : w (i+1) < w i := h.1
    have h₂ : Down (right i w) b := h.2
    have hi := Descent.bound (w := w.symm) (i := i) h₁ hw.inv
    rw [dual_down hw hi h₁, ih h₂ (hw.rightStep hi), act]
    rfl

theorem dual_short {n p : ℕ} {w : Perm} {b : Word} (hw : InRank n w)
    (hp : n-1 ≤ p) (h : Down w b) (hc : Dominant n (follow w b)) :
    dual p hw = act b (shape n p (code n (follow w b))) := by
  rw [dual_follow h hw, dual_dominant _ hp hc]

end
end KeyLab
