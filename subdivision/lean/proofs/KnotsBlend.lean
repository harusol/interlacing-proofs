import KnotsWindow

noncomputable section
namespace Spline.Knots
open Multiset
variable {R : Type*} [Field R] [LinearOrder R]

/-- A divided difference normalized by the span of its nodes. -/
def basis (J : R → ℕ → R) (g : ℤ → R) (n : ℕ) (j : ℤ) : R :=
  (g (j+n+1) - g j) * diff J (window g j (n+2))

theorem blend (J : R → ℕ → R) (s : Multiset R) {a b c : R}
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) :
    (b-a) * diff J (s.erase c) =
    (c-a) * diff J (s.erase b) + (b-c) * diff J (s.erase a) := by
  linear_combination (b-c) * diff_pair J s hc ha + (c-a) * diff_pair J s hc hb

theorem expanded (J : R → ℕ → R) (g : ℤ → R) (p j : ℤ) (n : ℕ)
    (hl : j < p) (hr : p ≤ j+n+1) :
    basis J (drop g p) n j =
    (g p - g j) * diff J (window g j (n+2)) +
    (g (j+1+n+1) - g p) * diff J (window g (j+1) (n+2)) := by
  let s := window g j (n+2+1)
  have ea : s = g j ::ₘ window g (j+1) (n+2) := rfl
  have eb : s = g (j+1+n+1) ::ₘ window g j (n+2) := by
    rw [show j+1+n+1 = j + ↑(n+2) by omega]
    exact snoc _ _ _
  have ec : s = g p ::ₘ window (drop g p) j (n+2) := enlarged _ _ _ _ hl.le (by omega)
  have ha : g j ∈ s := by rw [ea]; exact mem_cons_self _ _
  have hb : g (j+1+n+1) ∈ s := by rw [eb]; exact mem_cons_self _ _
  have hc : g p ∈ s := by rw [ec]; exact mem_cons_self _ _
  have h := blend J s ha hb hc
  have erase {x : R} {t : Multiset R} (e : s = x ::ₘ t) : s.erase x = t := by
    rw [e, erase_cons_head]
  rw [erase ea, erase eb, erase ec] at h
  rw [basis, drop, if_neg hr.not_gt, drop, if_pos hl,
    show j + n + 1 + 1 = j + 1 + n + 1 by omega]
  exact h

theorem interior (J : R → ℕ → R) (g : ℤ → R) (hg : Monotone g) (p j : ℤ) (n : ℕ)
    (ha : drop g p j < g p) (hb : g p < drop g p (j+n+1)) :
    basis J (drop g p) n j =
    L (drop g p) n (g p) j * basis J g n j + D (drop g p) n (g p) j * basis J g n (j+1) := by
  have hl : j < p := by
    by_contra h
    rw [drop, if_neg h] at ha
    exact ha.not_ge (hg (by omega))
  have hr : p ≤ j+n+1 := by
    by_contra h
    rw [drop, if_pos (by omega)] at hb
    exact hb.not_ge (hg (by omega))
  have hmax : max (g p) (drop g p (j+n)) = g (j+n+1) := by
    rw [drop]
    split
    · rw [max_eq_left (hg (by omega)), show j + n + 1 = p by omega]
    · exact max_eq_right (hg hr)
  have hmin : min (g p) (drop g p (j+1)) = g (j+1) := by
    rw [drop]
    split
    · exact min_eq_right (hg (by omega))
    · rw [min_eq_left (hg (by omega)), show j+1 = p by omega]
  rw [expanded J g p j n hl hr, L, D, left, right, if_neg ha.not_ge, if_neg ha.not_ge,
    if_neg hb.not_ge, if_neg hb.not_ge, hmax, hmin]
  have h0 : drop g p j = g j := if_pos hl
  have h1 : drop g p (j+n+1) = g (j+1+n+1) := by
    rw [drop, if_neg hr.not_gt, show j+n+1+1 = j+1+n+1 by omega]
  rw [h0] at ha ⊢
  rw [h1] at hb ⊢
  have hL := sub_ne_zero.mpr (lt_of_lt_of_le ha (hg hr)).ne'
  have hR := sub_ne_zero.mpr (lt_of_le_of_lt (hg (by omega : j+1 ≤ p)) hb).ne'
  rw [basis, basis, ← mul_assoc, div_mul_cancel₀ _ hL, ← mul_assoc _ _ (diff _ _),
    div_mul_cancel₀ _ hR]

#print axioms interior
end Spline.Knots
