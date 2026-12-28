import EulerianGrid

noncomputable section
namespace Spline.Eulerian
open Knots
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

theorem coarse_tn (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R] (n : ℕ) :
    TN (data (columns R n) (lattice R) n) := by
  have e (i l : ℤ) : data (columns R n) (repeated R n) n i l = if i = l then 1 else 0 := by
    simpa only [block_eta] using diagonal R n i (l / (n+1 : ℕ)) (slot (n+1) l)
  have h : TN (data (columns R n) (repeated R n) n) := by
    apply Insertion.tn
    constructor
    · intro i l; rw [e]; split <;> simp
    · intro i l h; rw [e] at h; left; by_contra hn; exact h (if_neg hn)
  have hg : StrictMono (first n) := fun _ _ h => block_lt_of_lt h _ _
  rw [show lattice R = repeated R n ∘ first n from funext (fun i => (at_first R n i).symm)]
  exact tn_subgrid _ (repeated_mono _ _) h hg

theorem factor_location (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {n : ℕ} (u : ℤ) (j : Fin (n+1)) (k : ℕ) (hk : k < n) :
    repeated R n (block u j + k + 1) = if k < n-j.val then (u : R) else ↑(u+1 : ℤ) := by
  have hm := repeated_mono R n
  split
  · refine le_antisymm (le_trans (hm ?_) (at_last R n u).le)
      (le_trans (at_block R u j).ge (hm (by omega)))
    simp only [first, block, mul_add, mul_one, Fin.val_zero, Int.natCast_zero]; omega
  · refine le_antisymm (le_trans (hm (by omega)) (at_next R u j).le)
      (le_trans (at_first R n (u+1)).ge (hm ?_))
    simp only [first, block, mul_add, mul_one, Fin.val_zero, Int.natCast_zero]; omega

theorem samples (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {n : ℕ} (u : ℤ) (j : Fin (n+1)) (x : ℤ) :
    columns R n (block u j) x 0 = powers R n j.val (x-(u+1)) := by
  let d := x-(u+1)
  have h (k : ℕ) (hk : k ≤ n) :
      jet (repeated R n) (↑(u+1 : ℤ)) (block u j) k x 0 =
      if d < 0 then 0 else (d : R)^(k-(n-j.val)) * ((d : R)+1)^(min k (n-j.val)) := by
    induction k with
    | zero =>
      rw [jet]
      by_cases hd : d < 0
      · have hx : (x : R) < ↑(u+1 : ℤ) := Int.cast_lt.mpr (by unfold d at hd; omega)
        push_cast at hx
        simp [hx.not_ge, hd]
      · have hx : ↑(u+1 : ℤ) ≤ (x : R) := Int.cast_le.mpr (by unfold d at hd; omega)
        push_cast at hx
        simp [hx, hd]
    | succ k ih =>
      rw [jet, factor, if_pos rfl, add_zero, ih (by omega), factor_location R u j k hk]
      by_cases hd : d < 0
      · simp [hd]
      rw [if_neg hd, if_neg hd]
      split
      · rw [show k+1-(n-j.val) = k-(n-j.val) by omega,
          show min (k+1) (n-j.val) = min k (n-j.val)+1 by omega, pow_succ,
          show (x : R) - u = (d : R)+1 by unfold d; push_cast; ring]
        ring
      · rw [show k+1-(n-j.val) = k-(n-j.val)+1 by omega,
          show min (k+1) (n-j.val) = min k (n-j.val) by omega, pow_succ,
          show (x : R) - ↑(u+1 : ℤ) = (d : R) by unfold d; push_cast; ring]
        ring
  rw [columns_block, h n le_rfl, Nat.sub_sub_self (by omega), min_eq_right (by omega)]
  rfl

#print axioms coarse_tn
#print axioms samples
end Spline.Eulerian
