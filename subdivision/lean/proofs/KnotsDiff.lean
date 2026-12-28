import KnotsMatrix
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

noncomputable section
namespace Spline.Knots
open Multiset
variable {R : Type*} [Field R] [LinearOrder R]

omit [Field R] [LinearOrder R] in
private theorem ne_zero_of_mem {s : Multiset R} {x : R} (h : x ∈ s) : s ≠ 0 := by
  intro e
  simp [e] at h

def PairIn (s : Multiset R) (p : R × R) : Prop := p.1 ∈ s ∧ p.2 ∈ s ∧ p.1 ≠ p.2

open Classical in
/-- Confluent divided differences. The input J x k is the Taylor coefficient
of degree k at x. At a mixed multiset choose any two distinct nodes. -/
def diff (J : R → ℕ → R) (s : Multiset R) : R :=
  if h : ∃ p, PairIn s p then
    (diff J (s.erase h.choose.1) - diff J (s.erase h.choose.2)) /
      (h.choose.2 - h.choose.1)
  else if h' : ∃ x, x ∈ s then J h'.choose (s.card - 1) else 0
termination_by s.card
decreasing_by
  · have hm := h.choose_spec.1
    have := card_pos.mpr (ne_zero_of_mem hm)
    rw [card_erase_of_mem hm, Nat.pred_eq_sub_one]; omega
  · have hm := h.choose_spec.2.1
    have := card_pos.mpr (ne_zero_of_mem hm)
    rw [card_erase_of_mem hm, Nat.pred_eq_sub_one]; omega

variable (J : R → ℕ → R)

theorem diff_pure (x : R) (s : Multiset R) (hx : x ∈ s) (hs : ∀ y ∈ s, y = x) :
    diff J s = J x (s.card - 1) := by
  have h : ¬ ∃ p, PairIn s p := by
    rintro ⟨p,h₁,h₂,h₃⟩
    exact h₃ ((hs _ h₁).trans (hs _ h₂).symm)
  have h' : ∃ y, y ∈ s := ⟨_,hx⟩
  rw [diff, dif_neg h, dif_pos h', hs _ h'.choose_spec]

theorem diff_pair (s : Multiset R) {a b : R} (ha : a ∈ s) (hb : b ∈ s) :
    diff J (s.erase a) - diff J (s.erase b) = (b-a) * diff J s := by
  induction s using (measure (fun t : Multiset R => t.card)).wf.induction generalizing a b with
  | h s ih =>
    by_cases hab : a = b
    · simp [hab]
    have hp : ∃ p, PairIn s p := ⟨(a,b),ha,hb,hab⟩
    let x := hp.choose.1
    let y := hp.choose.2
    have hx : x ∈ s := hp.choose_spec.1
    have hy : y ∈ s := hp.choose_spec.2.1
    have hxy : x ≠ y := hp.choose_spec.2.2
    have hn := sub_ne_zero.mpr hxy.symm
    have base : diff J (s.erase x) - diff J (s.erase y) = (y-x) * diff J s := by
      conv => rhs; arg 2; rw [diff, dif_pos hp]
      exact (mul_div_cancel₀ _ hn).symm
    have small {w : R} (hw : w ∈ s) : (measure (fun t : Multiset R => t.card)).rel (s.erase w) s := by
      change (s.erase w).card < s.card
      have := card_pos.mpr (ne_zero_of_mem hw)
      rw [card_erase_of_mem hw, Nat.pred_eq_sub_one]; omega
    have oneSide (z : R) (hz : z ∈ s) :
        diff J (s.erase x) - diff J (s.erase z) = (z-x) * diff J s := by
      by_cases hzx : z = x
      · simp [hzx]
      by_cases hzy : z = y
      · exact hzy.symm ▸ base
      have ex := ih _ (small hx) ((mem_erase_of_ne hxy.symm).mpr hy) ((mem_erase_of_ne hzx).mpr hz)
      have ey := ih _ (small hy) ((mem_erase_of_ne hxy).mpr hx) ((mem_erase_of_ne hzy).mpr hz)
      have ez := ih _ (small hz) ((mem_erase_of_ne (Ne.symm hzx)).mpr hx) ((mem_erase_of_ne (Ne.symm hzy)).mpr hy)
      rw [erase_comm s y x] at ey
      rw [erase_comm s z x, erase_comm s z y] at ez
      apply mul_left_cancel₀ hn
      linear_combination ex - ey + ez + (z-x) * base
    linear_combination oneSide b hb - oneSide a ha

#print axioms diff_pair
end Spline.Knots
