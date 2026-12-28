import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
A necessary condition for interlacing, valid for repeated real roots and
without any restriction on their signs. Roots are taken with multiplicity.
-/

namespace KeyLab
noncomputable section
open Polynomial

/-- The inequalities b₀ ≤ a₁ ≤ b₁ ≤ … ≤ aᵣ ≤ bᵣ.
The three arguments are [a₁,...,aᵣ], b₀ and [b₁,...,bᵣ]. -/
inductive Sandwich : List ℝ → ℝ → List ℝ → Prop
  | nil (b : ℝ) : Sandwich [] b []
  | step {a b c : ℝ} {u v : List ℝ} (h : b ≤ a) (h' : a ≤ c)
      (t : Sandwich u c v) : Sandwich (a::u) b (c::v)

/-- Real-rooted interlacing in the degree-gap-one case. The two lists
give all roots with multiplicity, since they are equal as multisets to the
root multisets and both polynomials split over ℝ. -/
def InterlacesUp (f g : ℝ[X]) : Prop :=
  f.Splits ∧ g.Splits ∧ ∃ (u : List ℝ) (b : ℝ) (v : List ℝ),
    (u : Multiset ℝ) = f.roots ∧ ((b :: v : List ℝ) : Multiset ℝ) = g.roots ∧ Sandwich u b v

def sqSum (s : Multiset ℝ) : ℝ := (s.map (fun x => x^2)).sum

@[simp] lemma sqSum_cons (x : ℝ) (s : Multiset ℝ) :
    sqSum (x ::ₘ s) = x^2 + sqSum s := by simp [sqSum]

lemma sq_pos_part (x : ℝ) : (max x 0)^2 ≤ x^2 := by
  rcases le_total x 0 with hx | hx
  · rw [max_eq_right hx]
    simpa using sq_nonneg x
  rw [max_eq_left hx]

lemma sq_between {a b c : ℝ} (h : b ≤ a) (h' : a ≤ c) :
    a^2 + (max b 0)^2 ≤ b^2 + (max c 0)^2 := by
  rcases le_total a 0 with ha | ha
  · rw [max_eq_right (h.trans ha)]
    nlinarith [sq_nonneg (max c 0)]
  rw [max_eq_left (ha.trans h')]
  nlinarith [sq_pos_part b]

/-- Reserve the positive part of the first upper root for the previous gap. -/
theorem Sandwich.sum_sq_aux {u v : List ℝ} {b : ℝ} (h : Sandwich u b v) :
    sqSum u + (max b 0)^2 ≤ sqSum (b :: v : List ℝ) := by
  induction h with
  | nil b => simpa [sqSum] using sq_pos_part b
  | @step a b c u v h h' t ih =>
    have hcons (a : ℝ) (u : List ℝ) : ((a :: u : List ℝ) : Multiset ℝ) = a ::ₘ (u : Multiset ℝ) := rfl
    simp only [hcons, sqSum_cons] at ih ⊢
    linarith [sq_between h h']

theorem InterlacesUp.sum_sq {f g : ℝ[X]} (h : InterlacesUp f g) :
    sqSum f.roots ≤ sqSum g.roots := by
  obtain ⟨_, _, u, b, v, hf, hg, hs⟩ := h
  rw [← hf, ← hg]
  exact (le_add_of_nonneg_right (sq_nonneg (max b 0))).trans hs.sum_sq_aux

lemma esymm_one (s : Multiset ℝ) : s.esymm 1 = s.sum := by
  simp [Multiset.esymm, Multiset.powersetCard_one]

lemma esymm_two_cons (x : ℝ) (s : Multiset ℝ) :
    (x ::ₘ s).esymm 2 = s.esymm 2 + x * s.sum := by
  simp [Multiset.esymm, Multiset.powersetCard_one]
  simpa using (Multiset.sum_map_mul_left (s := s) (f := id) (a := x))

theorem sqSum_formula (s : Multiset ℝ) : sqSum s = s.sum^2 - 2 * s.esymm 2 := by
  induction s using Multiset.induction_on with
  | empty => simp [sqSum, Multiset.esymm]
  | cons x s ih =>
    rw [sqSum_cons, ih, Multiset.sum_cons, esymm_two_cons]
    ring

/-- The first two Newton identities, via the actual roots of the polynomial. -/
theorem vieta_sq {f : ℝ[X]} (hs : f.Splits) (hd : 2 ≤ f.natDegree) :
    sqSum f.roots =
      (f.coeff (f.natDegree-1) / f.leadingCoeff)^2 -
      2 * (f.coeff (f.natDegree-2) / f.leadingCoeff) := by
  have hn : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (n := 0) (by omega))
  rw [coeff_eq_esymm_roots_of_splits hs (Nat.sub_le _ 1),
    coeff_eq_esymm_roots_of_splits hs (Nat.sub_le _ 2),
    Nat.sub_sub_self (by omega : 1 ≤ f.natDegree), Nat.sub_sub_self hd, esymm_one, sqSum_formula]
  field_simp

/-- A triple of signed negative evaluations, stored as exact integers. -/
structure Triple where
  a : ℤ
  b : ℤ
  c : ℤ
  deriving Repr

/-- Top coefficients after clearing the denominator (1−t)^(d+1).
The degree of the numerator is d−1 when a ≠ 0. -/
def Top (d : ℕ) (f : ℝ[X]) (v : Triple) : Prop :=
  f.natDegree = d-1 ∧ f.leadingCoeff = v.a ∧
  f.coeff (d-2) = (v.b : ℝ) - (d+1 : ℝ) * v.a ∧
  f.coeff (d-3) = (v.c : ℝ) - (d+1 : ℝ) * v.b + (d : ℝ) * (d+1 : ℝ) / 2 * v.a

def Triple.score (v : Triple) : ℤ := v.b ^ 2 - 2 * v.a * v.c

def Triple.weight (v : Triple) : ℤ := v.a ^ 2

/-- Positive gap certifies failure. Only integer arithmetic is involved. -/
def gap (v w : Triple) : ℤ := v.score * w.weight - (w.score + w.weight) * v.weight

lemma Top.nonzero {d : ℕ} {f : ℝ[X]} {v : Triple} (h : Top d f v) (hd : 3 ≤ d) :
    (v.a : ℝ) ≠ 0 := by
  rw [← h.2.1]
  exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (n := 0) (by rw [h.1]; omega))

theorem Top.sqSum {d : ℕ} {f : ℝ[X]} {v : Triple} (h : Top d f v) (hd : 3 ≤ d)
    (hs : f.Splits) :
    KeyLab.sqSum f.roots = (v.score : ℝ) / (v.weight : ℝ) + (d+1 : ℝ) := by
  have hn := h.nonzero hd
  obtain ⟨hdeg, ha, hb, hc⟩ := h
  rw [vieta_sq hs (by omega), hdeg, show d - 1 - 1 = d - 2 by omega,
    show d - 1 - 2 = d - 3 by omega, ha, hb, hc, Triple.score, Triple.weight]
  push_cast
  field_simp
  ring

theorem interlacing_gap_nonpos {d : ℕ} {f g : ℝ[X]} {v w : Triple}
    (hd : 3 ≤ d) (hf : Top d f v) (hg : Top (d+1) g w) (hi : InterlacesUp f g) :
    gap v w ≤ 0 := by
  have h₁ : 0 < (v.weight : ℝ) := by
    rw [Triple.weight, Int.cast_pow]
    exact sq_pos_of_ne_zero (hf.nonzero hd)
  have h₂ : 0 < (w.weight : ℝ) := by
    rw [Triple.weight, Int.cast_pow]
    exact sq_pos_of_ne_zero (hg.nonzero (by omega))
  have h := hi.sum_sq
  rw [hf.sqSum hd hi.1, hg.sqSum (by omega) hi.2.1, Nat.cast_add, Nat.cast_one] at h
  have hr : (v.score : ℝ) / (v.weight : ℝ) ≤
      ((w.score : ℝ) + (w.weight : ℝ)) / (w.weight : ℝ) := by
    rw [add_div, div_self h₂.ne']
    linarith
  rw [div_le_div_iff₀ h₁ h₂] at hr
  rw [gap, sub_nonpos]
  exact_mod_cast hr

theorem not_interlaces_of_gap {d : ℕ} {f g : ℝ[X]} {v w : Triple}
    (hd : 3 ≤ d) (hf : Top d f v) (hg : Top (d+1) g w) (h : 0 < gap v w) :
    ¬ InterlacesUp f g := fun hi => not_lt_of_ge (interlacing_gap_nonpos hd hf hg hi) h

end
end KeyLab
