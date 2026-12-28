import KnotsDiff

noncomputable section
namespace Spline.Knots
open Multiset
variable {R : Type*}

/-- Multiset of k consecutive knots, starting at j. -/
def window (g : ℤ → R) (j : ℤ) : ℕ → Multiset R
  | 0 => 0
  | k+1 => g j ::ₘ window g (j+1) k

theorem snoc (g : ℤ → R) (j : ℤ) (k : ℕ) :
    window g j (k+1) = g (j+k) ::ₘ window g j k := by
  induction k generalizing j with
  | zero => simp [window]
  | succ k ih =>
    rw [window, ih, cons_swap, show j + 1 + k = j + (↑(k+1) : ℤ) by omega]
    rfl

/-- Deleting position p of the new grid recovers the old grid. -/
def drop (g : ℤ → R) (p j : ℤ) := if j < p then g j else g (j+1)

variable (g : ℤ → R) (p j : ℤ) (k : ℕ)

theorem shifted (h : p ≤ j) : window (drop g p) j k = window g (j+1) k := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih => rw [window, window, ih _ (by omega), drop, if_neg h.not_gt]

theorem fixed (h : j+k ≤ p) : window (drop g p) j k = window g j k := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih => rw [window, window, ih _ (by omega), drop, if_pos (by omega)]

theorem enlarged (hl : j ≤ p) (hr : p ≤ j+k) :
    window g j (k+1) = g p ::ₘ window (drop g p) j k := by
  induction k generalizing j with
  | zero => rw [show j = p by omega]; rfl
  | succ k ih =>
    rcases hl.eq_or_lt with rfl | h
    · rw [window, shifted g _ _ _ le_rfl]
    · rw [window, ih _ (by omega) (by omega), cons_swap]
      conv => rhs; arg 2; rw [window, drop, if_pos h]

variable [LinearOrder R]

theorem drop_mono (hg : Monotone g) : Monotone (drop g p) := by
  intro a b hab
  unfold drop
  split_ifs <;> apply hg <;> omega

theorem copies (hg : Monotone g) (hl : g p ≤ drop g p j) :
    window (drop g p) j (k+1) = window g (j+1) (k+1) := by
  by_cases h : p ≤ j
  · exact shifted _ _ _ _ h
  have he : g p = g j := le_antisymm (by rwa [drop, if_pos (by omega)] at hl) (hg (by omega))
  by_cases ht : p ≤ j + (↑(k+1) : ℤ)
  · have hw := enlarged g p j (k+1) (by omega) ht
    rw [window, he] at hw
    exact (cons_inj_right _ |>.mp hw).symm
  rw [fixed _ _ _ _ (by omega)]
  have hw := snoc g j (k+1)
  have hend : g (j+↑(k+1)) = g j := le_antisymm ((hg (by omega : j+↑(k+1) ≤ p)).trans he.le)
    (hg (by omega))
  rw [window, hend] at hw
  exact (cons_inj_right _ |>.mp hw).symm

theorem stays (hg : Monotone g) (hr : drop g p (j+k) ≤ g p) :
    window (drop g p) j (k+1) = window g j (k+1) := by
  by_cases h : j+k < p
  · exact fixed _ _ _ _ (by omega)
  have he : g p = g (j+↑(k+1)) := le_antisymm (hg (by omega)) (by
    rw [drop, if_neg h] at hr
    rwa [show j+↑(k+1) = j+k+1 by omega])
  by_cases ht : j ≤ p
  · have hw := enlarged g p j (k+1) ht (by omega)
    rw [snoc, he] at hw
    exact (cons_inj_right _ |>.mp hw).symm
  rw [shifted _ _ _ _ (by omega)]
  have hw := snoc g j (k+1)
  have hend : g j = g (j+↑(k+1)) := le_antisymm (hg (by omega)) (he.ge.trans (hg (by omega)))
  rw [window, hend] at hw
  exact (cons_inj_right _ |>.mp hw)

#print axioms copies
#print axioms stays
end Spline.Knots
