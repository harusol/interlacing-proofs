import Rank29.Shifted

/-!
Inserting a fixed point on the left. A full row of translated operators
transports the factors (Xⱼ−1) on a prefix to the common determinant.
-/
namespace KeyLab.Sparse
noncomputable section
open MvPolynomial Finset Kernel

def pad (n r : ℕ) : Poly := ∏ j ∈ range n, if j < r then X j - 1 else X j

@[simp] lemma pad_zero (n : ℕ) : pad n 0 = det n := by
  simp [pad, det]

lemma pad_swap {i n r : ℕ} (hi : i+1 < n) (hr : i+1 < r ∨ r ≤ i) :
    σ i (pad n r) = pad n r := by
  rw [pad, map_prod]
  refine prod_equiv (s i) ?_ ?_
  · intro j
    simp only [mem_range, s, Equiv.swap_apply_def]
    split_ifs <;> omega
  intro j _
  have he : s i j < r ↔ j < r := by
    simp only [s, Equiv.swap_apply_def]
    split_ifs <;> omega
  rw [if_congr he rfl rfl]
  split <;> simp only [map_sub, map_one, rename_X]

lemma pad_slide {i n : ℕ} (hi : i < n) :
    X i * pad n (i+1) = (X i - 1) * pad n i := by
  have hmem : i ∈ range n := mem_range.mpr hi
  unfold pad
  rw [← mul_prod_erase _ _ hmem, ← mul_prod_erase (range n)
    (fun j => if j < i then (X j - 1 : Poly) else X j) hmem,
    if_pos (Nat.lt_succ_self _), if_neg (lt_irrefl _), mul_left_comm]
  congr 2
  refine prod_congr rfl fun j hj => ?_
  have := (mem_erase.mp hj).1
  split_ifs <;> first | rfl | omega

lemma pad_step {i n : ℕ} (hi : i+1 < n) (f : Poly) :
    D i (pad n (i+1) * f) = pad n i * T i f := by
  rw [← T_mul (pad_swap hi (Or.inr (le_refl i)))]
  symm
  exact T_eq_D (by rw [← mul_assoc, pad_slide (by omega : i < n), mul_assoc])

theorem row_shift {n r : ℕ} (hr : r < n) (f : Poly) :
    act (List.range r) (pad n r * f) = det n * Tact (List.range r) f := by
  induction r generalizing f with
  | zero => simp [act]
  | succ r ih =>
    rw [List.range_succ, act_append, act, act, pad_step hr,
      ih (by omega), Tact_append]
    rfl

def grow (r : ℕ) (c : ℕ → ℕ) (j : ℕ) := c j + if j < r then 1 else 0

lemma pad_shape {n p : ℕ} {c : ℕ → ℕ} (hc : ∀ j, c j ≤ p) (r : ℕ) :
    pad n r * shape n p c = shape n (p+1) (grow r c) := by
  rw [pad, shape, shape, ← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  have hj := hc j
  rw [grow, cell, cell]
  split
  · rw [pow_succ, Nat.add_sub_add_right]
    ring
  rw [Nat.add_zero, show p+1-c j=p-c j+1 by omega, pow_succ]
  ring

def raised (c : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => c
  | k+1 => grow (k+3) (raised c k)

lemma raised_le {p : ℕ} {c : ℕ → ℕ} (hc : ∀ j, c j ≤ p) (k j : ℕ) :
    raised c k j ≤ p+k := by
  induction k with
  | zero => exact hc _
  | succ k ih =>
    rw [raised, grow]
    split <;> omega

def longWord : ℕ → Word
  | 0 => []
  | k+1 => List.range (k+3) ++ longWord k

lemma long_valid (k : ℕ) : Valid (k+3) (longWord k) := by
  induction k with
  | zero => exact valid_nil _
  | succ k ih =>
    intro j hj
    rw [longWord, List.mem_append, List.mem_range] at hj
    rcases hj with h | h
    · omega
    have := ih j h
    omega

/-- A uniform row recursion, with the initial three-column shape and its
additional short word left as parameters. -/
theorem row_recursion {p n : ℕ} {c : ℕ → ℕ} {b : Word} (hc : ∀ j, c j ≤ p)
    (hb : Valid 3 b) (k : ℕ) (hk : k+3 ≤ n) :
    act (longWord k ++ b) (shape n (p+k) (raised c k)) =
      det n ^ k * Tact (longWord k) (act b (shape n p c)) := by
  induction k with
  | zero => simp [longWord, raised]
  | succ k ih =>
    have hs : ∀ i ∈ longWord k ++ b, σ i (pad n (k+3)) = pad n (k+3) := by
      intro i hi
      have hbound : i+1 < k+3 := by
        rcases List.mem_append.mp hi with ha | ha
        · exact long_valid k i ha
        have := hb i ha
        omega
      exact pad_swap (by omega) (Or.inl hbound)
    have hd : ∀ i ∈ List.range (k+3), σ i (det n ^ k) = det n ^ k := by
      intro i hi
      rw [List.mem_range] at hi
      rw [map_pow, σ_det_left (by omega : i+1 < n)]
    rw [longWord, List.append_assoc, act_append, raised, show p+(k+1)=p+k+1 by omega,
      ← pad_shape (raised_le hc k), act_mul _ hs, ih (by omega),
      row_shift (by omega), Tact_mul _ hd, Tact_append, pow_succ']
    ring

lemma det_atom {p : ℕ} (hp : 15 ≤ p) (n k h : ℕ) :
    det n ^ k * atom n p h = atom n (p+k) h := by
  rw [det, atom, atom, ← prod_pow, ← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  have := digit_lt h j
  rw [← pow_add, show k+(p-digit h j)=p+k-digit h j by omega]

lemma det_lin {p : ℕ} (hp : 15 ≤ p) (n k : ℕ) (t : Tape) :
    det n ^ k * lin (atom n p) t = lin (atom n (p+k)) t := by
  change AddMonoidHom.mulLeft _ _ = _
  rw [lin_map]
  exact congrArg (fun f => lin f t) (funext (det_atom hp n k))

end
end KeyLab.Sparse
