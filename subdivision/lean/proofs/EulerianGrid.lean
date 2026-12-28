import EulerianFine

noncomputable section
namespace Spline.Eulerian
open Knots
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

def repeated (R : Type*) [Field R] (n : ℕ) (i : ℤ) : R := ((i / (n+1 : ℕ) : ℤ) : R)

theorem repeated_mono (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R] (n : ℕ) :
    Monotone (repeated R n) := by
  intro i k h
  apply Int.cast_le.mpr
  by_contra! he
  have ht := block_lt_of_lt he (slot (n+1) k) (slot (n+1) i)
  rw [block_eta, block_eta] at ht
  exact h.not_gt ht

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem at_block (R : Type*) [Field R] {n : ℕ} (u : ℤ) (j : Fin (n+1)) :
    repeated R n (block u j) = u := by rw [repeated, block_div]

def first (n : ℕ) (u : ℤ) := block u (0 : Fin (n+1))

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem at_first (R : Type*) [Field R] (n : ℕ) (u : ℤ) :
    repeated R n (first n u) = u := at_block _ _ _

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem at_last (R : Type*) [Field R] (n : ℕ) (u : ℤ) :
    repeated R n (first n (u+1)-1) = u := by
  rw [show first n (u+1)-1 = block u (Fin.last n) by
    simp [first, block]; ring, at_block]

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem at_next (R : Type*) [Field R] {n : ℕ} (u : ℤ) (j : Fin (n+1)) :
    repeated R n (block u j + n + 1) = ↑(u+1 : ℤ) := by
  rw [show block u j + n + 1 = block (u+1) j by unfold block; push_cast; ring, at_block]

def columns (R : Type*) [Field R] [LinearOrder R] (n : ℕ) (l : ℤ) :=
  jet (repeated R n) (↑(l / (n+1 : ℕ) + 1 : ℤ)) l n

omit [IsStrictOrderedRing R] in
theorem columns_block (R : Type*) [Field R] [LinearOrder R] {n : ℕ} (u : ℤ) (j : Fin (n+1)) :
    columns R n (block u j) = jet (repeated R n) (↑(u+1 : ℤ)) (block u j) n := by
  rw [columns, block_div]

theorem diagonal (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R] (n : ℕ)
    (i u : ℤ) (j : Fin (n+1)) :
    data (columns R n) (repeated R n) n i (block u j) = if i = block u j then 1 else 0 := by
  let p := first n (u+1)
  have hl : block u j < p := block_lt_of_lt (by omega) _ _
  have hp : repeated R n (p-1) < repeated R n p := by
    unfold p; rw [at_last, at_first]; exact Int.cast_lt.mpr (by omega)
  have ha : repeated R n (block u j) = repeated R n (p-1) := by unfold p; rw [at_last, at_block]
  have hb : repeated R n (block u j+n+1) ≤ repeated R n p := by unfold p; rw [at_next, at_first]
  have he : p ≤ block u j+n+1 := by
    unfold p first block
    simp only [Fin.val_zero, Int.natCast_zero, mul_add, mul_one]; omega
  have ht := top _ (repeated_mono R n) _ p hl hp ha n hb
  rw [show repeated R n p = ↑(u+1 : ℤ) from at_first _ _ _] at ht
  unfold data basis
  rw [columns_block, show i+n+1 = i+↑(n+1) by omega, adjacent, ht, ht]
  split_ifs <;> first | ring1 | omega

#print axioms diagonal
end Spline.Eulerian
