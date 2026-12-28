import EulerianStep

noncomputable section
namespace Spline.Eulerian
open Knots Multiset
variable {R : Type*} [Field R] [LinearOrder R]

/-- During multiplication the jump of the top difference moves left until
it reaches the target slot. The cutoff knot is at p. -/
theorem top (g : ℤ → R) (hg : Monotone g) (l p : ℤ) (hl : l < p)
    (hp : g (p-1) < g p) (ha : g l = g (p-1)) (n : ℕ) (hb : g (l+n+1) ≤ g p) (i : ℤ) :
    diff (jet g (g p) l n) (window g i (n+1)) =
    if l < i ∧ p ≤ i+n then 1 else 0 := by
  induction n generalizing i with
  | zero =>
    have h : g p ≤ g i ↔ l < i ∧ p ≤ i + ↑(0 : ℕ) := by
      constructor
      · intro hi
        by_contra he
        exact hp.not_ge (hi.trans (hg (by omega)))
      · intro hi; exact hg (by omega)
    rw [window, window, pure_cons _ _ _ (by simp), jet, card_zero]
    simp only [h, and_true]
  | succ n ih =>
    have hu : g (l+n+1) ≤ g p := (hg (by omega : l+n+1 ≤ l+↑(n+1)+1)).trans hb
    let J := jet g (g p) l n
    have adj := adjacent J g i (n+1)
    rw [show i + ↑(n+1) = i+n+1 by omega] at adj
    change (g (i+n+1) - g i) * diff (jet g (g p) l n) _ = _ at adj
    unfold J at adj
    rw [ih hu, ih hu] at adj
    rw [jet, window, factor_diff, ih hu]
    by_cases h : l < i+1 ∧ p ≤ i+1+n ∧ ¬ (l < i ∧ p ≤ i+n)
    · rw [if_pos (show l < i+1 ∧ p ≤ i+1+n by omega), if_neg h.2.2, sub_zero] at adj
      rw [if_pos (show l < i+1 ∧ p ≤ i+1+n by omega)]
      by_cases he : i = l
      · subst i
        rw [if_neg (by omega)]
        rw [window] at adj
        linear_combination -adj
      · have e : g i = g (l+n+1) := by
          apply le_antisymm
          · exact (hg (by omega : i ≤ p-1)).trans (ha.ge.trans (hg (by omega)))
          · exact (hg (by omega : l+n+1 ≤ p-1)).trans (ha.ge.trans (hg (by omega)))
        rw [e, sub_self, zero_mul, add_zero, if_pos (by omega)]
    · have hz : diff (jet g (g p) l n) (window g i (n+2)) = 0 := by
        by_cases he : g (i+n+1) = g i
        · exact flat_zero _ hg _ _ _ _ he
        apply (mul_eq_zero.mp _).resolve_left (sub_ne_zero.mpr he)
        rw [adj]
        split_ifs <;> first | omega | exact sub_self _
      rw [window] at hz
      rw [hz, mul_zero, add_zero]
      split_ifs <;> first | rfl | omega

#print axioms top
end Spline.Eulerian
