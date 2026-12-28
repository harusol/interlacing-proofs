import Rank29.Prefix

/-!
The 42-letter word consists of a 21-letter word and a reversal of the
rightmost seven slots. Those slots are symmetric in the starting polynomial.
Consequently the translated operators require only 21 numerical transitions.
-/
namespace KeyLab.Sparse
noncomputable section
open MvPolynomial Kernel

set_option maxRecDepth 4096

def short : Word := [6,7,8,5,6,7,4,5,6,3,4,5,2,3,4,1,2,3,0,1,2]
def tail : Word := [3,4,5,6,7,8,3,4,5,6,7,3,4,5,6,3,4,5,3,4,3]

lemma long_seven : longWord 7 =
    [0,1,2,3,4,5,6,7,8,0,1,2,3,4,5,6,7,0,1,2,3,4,5,6,
     0,1,2,3,4,5,0,1,2,3,4,0,1,2,3,0,1,2] := rfl

lemma long_reduced : Reduced (longWord 7) := by
  rw [long_seven]
  simp only [Reduced, Ascent]
  decide +kernel

lemma short_tail_reduced : Reduced (short ++ tail) := by
  simp only [short, tail, List.cons_append, List.nil_append, Reduced, Ascent]
  decide +kernel

lemma perm_eq_range {n : ℕ} {a b : Word} (ha : Valid n a) (hb : Valid n b)
    (he : oneLine n (perm a) = oneLine n (perm b)) : perm a = perm b := by
  ext i
  by_cases hi : i < n
  · exact Nat.add_right_cancel (List.map_inj_left.mp he i (List.mem_range.mpr hi))
  rw [ha.inRank i (le_of_not_gt hi), hb.inRank i (le_of_not_gt hi)]

theorem long_perm : perm (longWord 7) = perm (short ++ tail) := by
  apply perm_eq_range (long_valid 7) (by simp [Valid, short, tail])
  decide +kernel

lemma tail_range : ∀ i ∈ tail, 3 ≤ i ∧ i+1 < 29 := by
  simp [tail]

lemma shape_swap {n i : ℕ} {c : ℕ → ℕ} (hi : i+1 < n) (he : c i = c (i+1)) (p : ℕ) :
    σ i (shape n p c) = shape n p c := by
  have ht : ∀ j, j ≠ i → j ≠ i+1 → σ i (cell p j (c j)) = cell p j (c j) :=
    fun _ hj hj' => cell_invariant hj hj' _ _
  rw [shape, pair_decomp hi, map_mul, pair_invariant (f := fun j => cell p j (c j)) ht, he]
  congr 1
  simp only [cell, map_mul, map_pow, map_sub, rename_X, map_one, s_left, s_right]
  exact mul_comm _ _

lemma tail_swap {b : Word} (hb : Valid 3 b) {i : ℕ} (hi : 3 ≤ i) {f : Poly}
    (hf : σ i f = f) : σ i (act b f) = act b f := by
  induction b with
  | nil => exact hf
  | cons j b ih =>
    have hj := hb.head
    rw [act, σ_D_distant (Or.inr (by omega : j+1 < i)), ih hb.tail]

theorem shorten {b : Word} (hb : Valid 3 b) (p a d e : ℕ) :
    Tact (longWord 7) (act b (shape 29 p (three a d e))) =
      Tact short (act b (shape 29 p (three a d e))) := by
  rw [Tact_unique long_reduced short_tail_reduced long_perm, Tact_append]
  have hf : ∀ i ∈ tail, σ i (act b (shape 29 p (three a d e))) =
      act b (shape 29 p (three a d e)) := by
    intro i hi
    obtain ⟨h₁,h₂⟩ := tail_range i hi
    refine tail_swap hb h₁ (shape_swap h₂ ?_ _)
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h₁
    rw [Nat.add_comm 3 j]
    rfl
  rw [Tact_fixed tail hf]

lemma raised_down {c : ℕ → ℕ} (hc : ∀ j, c (j+1) ≤ c j) (k j : ℕ) :
    raised c k (j+1) ≤ raised c k j := by
  induction k with
  | zero => exact hc _
  | succ k ih =>
    rw [raised, grow, grow]
    split_ifs <;> omega

lemma three_le {a b c p : ℕ} (ha : a ≤ p) (hb : b ≤ a) (hc : c ≤ b) (j : ℕ) :
    three a b c j ≤ p := by
  match j with
  | 0 => exact ha
  | 1 => exact hb.trans ha
  | 2 => exact hc.trans (hb.trans ha)
  | _+3 => exact Nat.zero_le _

theorem reduce_to_trace {w : Perm} {a b c : ℕ} {z : Word} {t : Tape}
    (hw : InRank 29 w) (ha : a < 16) (hb : b ≤ a) (hc : c ≤ b) (hz : Valid 3 z)
    (hd : Down w (longWord 7 ++ z))
    (hcode : ∀ j, j < 29 →
      code 29 (follow w (longWord 7 ++ z)) j = raised (three a b c) 7 j)
    (he : Tact short (assemble a b c z.reverse (atom 29 21)) = lin (atom 29 21) t) :
    dual 28 hw = lin (atom 29 28) t := by
  have hz' : Valid (3+26) z := by
    intro j hj
    have := hz j hj
    omega
  have hex : act z (shape 29 21 (three a b c)) = assemble a b c z.reverse (atom 29 21) :=
    expand_word hz' (by decide) ha (by omega) (by omega)
  have hug := row_recursion (three_le (by omega : a ≤ 21) hb hc) hz 7 (by decide : 7+3 ≤ 29)
  rw [dual_checked hw (by decide) hd hcode (raised_down (three_down hb hc) 7)]
  exact hug.trans (by rw [shorten hz, hex, he, det_lin (by decide : 15 ≤ 21)])

end
end KeyLab.Sparse
