import KeyLab.Reduced
import Mathlib.Data.Nat.Find

/-!
The code of the complement permutation. One right descent of w becomes a
right ascent of its complement. The code update will remove a single cell
from a dominant shape when the two old digits agree.
-/

namespace KeyLab
open Finset

def right (i : ℕ) (w : Perm) : Perm := (s i).trans w
@[simp] lemma right_apply (i : ℕ) (w : Perm) (j : ℕ) : right i w j = w (s i j) := rfl

lemma right_symm (i : ℕ) (w : Perm) : (right i w).symm = left i w.symm := rfl

lemma InRank.rightStep {n i : ℕ} {w : Perm} (h : InRank n w) (hi : i+1 < n) :
    InRank n (right i w) := by
  intro j hj
  rw [right_apply, s_out (by omega) (by omega), h j hj]

theorem invCount_inv {n : ℕ} {w : Perm} (hw : InRank n w) :
    invCount n w.symm = invCount n w := by
  have h := (reduced_iff (valid_reverse (expression_valid hw))).mp
    (reduced_reverse (expression_reduced hw))
  rw [perm_reverse, expression_perm, List.length_reverse, expression_length] at h
  exact h

theorem invCount_right_down {n i : ℕ} {w : Perm} (hw : InRank n w) (hi : i+1 < n)
    (hd : w (i+1) < w i) : invCount n (right i w) + 1 = invCount n w := by
  have he := invCount_left (hw.inv.leftStep hi) hi (Descent.asc (w := w.symm) (i := i) hd)
  rw [left_left, invCount_inv hw, ← right_symm, invCount_inv (hw.rightStep hi)] at he
  exact he.symm

/-- Count the entries after position i that exceed x. -/
def later (n : ℕ) (w : Perm) (i x : ℕ) : ℕ :=
  ∑ j ∈ range n, if i < j ∧ x < w j then 1 else 0

def code (n : ℕ) (w : Perm) (i : ℕ) := later n w i (w i)

def Dominant (n : ℕ) (w : Perm) := ∀ i, i+1 < n → code n w (i+1) ≤ code n w i

theorem later_bound (n : ℕ) (w : Perm) (i x : ℕ) : later n w i x ≤ n-1-i := by
  induction n with
  | zero => simp [later]
  | succ n ih =>
    unfold later at *
    rw [sum_range_succ]
    split_ifs <;> omega

theorem code_id (n i : ℕ) : code n (Equiv.refl _) i = n-1-i := by
  induction n with
  | zero => simp [code, later]
  | succ n ih =>
    unfold code later at *
    rw [sum_range_succ, ih]
    simp only [Equiv.refl_apply, and_self]
    split_ifs <;> omega

theorem later_mono {x y : ℕ} (h : x ≤ y) (n : ℕ) (w : Perm) (i : ℕ) :
    later n w i y ≤ later n w i x := by
  apply sum_le_sum
  intro j _
  split_ifs <;> omega

theorem later_step {n i : ℕ} (hi : i+1 < n) (w : Perm) (x : ℕ) :
    later n w i x = (if x < w (i+1) then 1 else 0) + later n w (i+1) x := by
  have h : i+1 ∈ range n := mem_range.mpr hi
  unfold later
  rw [← add_sum_erase _ _ h, ← add_sum_erase _ (fun j =>
    if i+1 < j ∧ x < w j then 1 else 0) h]
  simp only [lt_self_iff_false, false_and, ite_false, zero_add, Nat.lt_succ_self, true_and]
  congr 1
  apply sum_congr rfl
  intro j hj
  have := (mem_erase.mp hj).1
  split_ifs <;> omega

theorem code_step_up {n i : ℕ} {w : Perm} (hi : i+1 < n) (hu : w i < w (i+1)) :
    code n w (i+1) < code n w i := by
  rw [code, code, later_step hi, if_pos hu]
  have h := later_mono hu.le n w (i+1)
  omega

theorem code_step_down {n i : ℕ} {w : Perm} (hi : i+1 < n) (hd : w (i+1) < w i) :
    code n w i ≤ code n w (i+1) := by
  rw [code, code, later_step hi, if_neg (not_lt_of_ge hd.le), zero_add]
  exact later_mono hd.le _ _ _

lemma later_right {n i j : ℕ} (hi : i+1 < n) (hj : j ≠ i) (w : Perm) (x : ℕ) :
    later n (right i w) j x = later n w j x := by
  refine sum_equiv (s i) ?_ ?_
  · intro k
    simp only [s, Equiv.swap_apply_def, mem_range]
    split_ifs <;> omega
  intro k _
  rw [right_apply]
  have he : j < k ↔ j < s i k := by
    rw [s, Equiv.swap_apply_def]
    split_ifs <;> omega
  simp only [he]

theorem code_right_out {n i j : ℕ} (hi : i+1 < n) (hj : j ≠ i) (hj' : j ≠ i+1)
    (w : Perm) : code n (right i w) j = code n w j := by
  rw [code, code, later_right hi hj, right_apply, s_out hj hj']

theorem code_right_fst {n i : ℕ} {w : Perm} (hi : i+1 < n) (hd : w (i+1) < w i) :
    code n (right i w) i = code n w (i+1) + 1 := by
  rw [code, later_step hi, later_right hi (by omega), right_apply, right_apply, s_left, s_right,
    if_pos hd, add_comm]
  rfl

theorem code_right_snd {n i : ℕ} {w : Perm} (hi : i+1 < n) (hd : w (i+1) < w i) :
    code n (right i w) (i+1) = code n w i := by
  rw [code, code, later_right hi (by omega), right_apply, s_right, later_step hi,
    if_neg (not_lt_of_ge hd.le), zero_add]

lemma first_descent {n : ℕ} {w : Perm} (hw : InRank n w) (hne : w ≠ Equiv.refl _) :
    ∃ i, i+1 < n ∧ w (i+1) < w i ∧ ∀ j, j < i → w j < w (j+1) := by
  have hne' : w.symm ≠ Equiv.refl _ := by
    intro h
    exact hne (congrArg Equiv.symm h)
  have h : ∃ i, w (i+1) < w i := exists_descent hne'
  have hd := Nat.find_spec h
  exact ⟨Nat.find h, Descent.bound (w := w.symm) (i := Nat.find h) hd hw.inv, hd, fun j hj =>
    (ascent_or_descent j w.symm).resolve_right (Nat.find_min h hj)⟩

theorem Dominant.peel {n i : ℕ} {w : Perm} (h : Dominant n w) (hi : i+1 < n)
    (hd : w (i+1) < w i) (hm : ∀ j, j < i → w j < w (j+1)) :
    Dominant n (right i w) := by
  have he := le_antisymm (code_step_down hi hd) (h _ hi)
  have hk (j : ℕ) : code n (right i w) j = if j=i then code n w i + 1 else code n w j := by
    by_cases hj : j = i
    · subst j
      rw [if_pos rfl, code_right_fst hi hd, he]
    rw [if_neg hj]
    by_cases hj' : j = i+1
    · subst j
      rw [code_right_snd hi hd, he]
    exact code_right_out hi hj hj' _
  intro j hj
  rw [hk, hk]
  have hh := h j hj
  by_cases hji : j+1 = i
  · have hs := code_step_up hj (hm j (by omega))
    rw [if_pos hji, if_neg (by omega : j ≠ i), ← hji]
    omega
  rw [if_neg hji]
  split
  · rename_i hji'
    subst i
    omega
  exact hh

end KeyLab
