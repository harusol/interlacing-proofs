import KnotsSubgrid
import Mathlib.Algebra.Polynomial.Degree.Operations

noncomputable section
namespace Spline.Knots
open Multiset Polynomial
variable {R : Type*} [Field R] [LinearOrder R]

def factor (b : R) (J : R → ℕ → R) (x : R) (k : ℕ) :=
  (x-b) * J x k + if k = 0 then 0 else J x (k-1)

theorem pure_cons (J : R → ℕ → R) (b : R) (s : Multiset R) (h : ∀ x ∈ s, x = b) :
    diff J (b ::ₘ s) = J b s.card := by
  rw [diff_pure _ b _ (mem_cons_self _ _) (by
    intro x hx; exact (mem_cons.mp hx).elim id (h x)), card_cons, Nat.add_sub_cancel]

theorem factor_diff (J : R → ℕ → R) (b a : R) (s : Multiset R) :
    diff (factor b J) (a ::ₘ s) = diff J s + (a-b) * diff J (a ::ₘ s) := by
  induction s using (measure (fun t : Multiset R => t.card)).wf.induction generalizing a with
  | h s ih =>
    by_cases h : ∀ x ∈ s, x = a
    · rw [pure_cons _ _ _ h, pure_cons _ _ _ h, factor]
      induction s using Multiset.induction_on with
      | empty => rw [diff]; simp [PairIn]
      | cons x t _ =>
        have hx := h x (mem_cons_self _ _)
        subst x
        rw [pure_cons _ _ _ (fun y hy => h y (mem_cons_of_mem hy)), card_cons]
        simp [add_comm]
    push Not at h
    obtain ⟨x,hx,hne⟩ := h
    let t := s.erase x
    have ht : (measure (fun u : Multiset R => u.card)).rel t s := by
      change (s.erase x).card < s.card
      have hcard := congrArg Multiset.card (cons_erase hx)
      rw [card_cons] at hcard
      omega
    have eq (K : R → ℕ → R) :
        diff K (x ::ₘ t) - diff K (a ::ₘ t) = (x-a) * diff K (a ::ₘ x ::ₘ t) := by
      have e := diff_pair K (a ::ₘ x ::ₘ t) (mem_cons_self _ _) (mem_cons_of_mem (mem_cons_self x t))
      rw [erase_cons_head, cons_swap a x, erase_cons_head, cons_swap x a] at e
      exact e
    have he : s = x ::ₘ t := (cons_erase hx).symm
    rw [he]
    apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
    rw [← eq, ih t ht x, ih t ht a]
    linear_combination (a-b) * eq J

#print axioms factor_diff
end Spline.Knots
