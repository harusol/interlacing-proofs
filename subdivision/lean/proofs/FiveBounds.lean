import FivePanel
import Eight
import Mathlib.Tactic.FieldSimp

namespace Five

/-- The interpolation parameter is allowed to take either endpoint. -/
structure Bounds (s B d c x : ℚ) : Prop where
  hs : 1 ≤ s
  hb : 1 ≤ B
  hd : 1 ≤ d
  link : c - 2*(d-1) = (d-1)*x
  lower : 6*s-2 ≤ (B+1)*x
  upper : (s+B)*x ≤ 3*s^2+(2*s-2)*B+1

variable {s B d c x : ℚ}

theorem choose_x (hs : 1 ≤ s) (hb : 1 ≤ B) (hd : 1 ≤ d)
    (low : (6*s-2)*(d-1) ≤ (B+1)*(c-2*(d-1)))
    (high : (s+B)*(c-2*(d-1)) ≤ (d-1)*(3*s^2+(2*s-2)*B+1)) :
    ∃ x : ℚ, Bounds s B d c x := by
  have hB : 0 < B+1 := by linarith
  have hS : 0 < s+B := by linarith
  rcases hd.eq_or_lt with he|hlt
  · subst d
    have hc : c = 0 := by
      simp only [sub_self, mul_zero, sub_zero, zero_mul] at low high
      exact le_antisymm (nonpos_of_mul_nonpos_right high hS) (nonneg_of_mul_nonneg_right low hB)
    refine ⟨(6*s-2)/(B+1),hs,hb,le_rfl,by rw [hc]; ring,?_,?_⟩
    · rw [mul_div_cancel₀ _ hB.ne']
    · rw [← mul_div_assoc, div_le_iff₀ hB]
      have hp := mul_nonneg (mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hb))
        (show 0 ≤ 2*B+3*s+1 by linarith)
      linarith only [hp]
  · have hp : 0 < d-1 := sub_pos.mpr hlt
    refine ⟨(c-2*(d-1))/(d-1),hs,hb,hd,?_,?_,?_⟩
    · rw [mul_div_cancel₀ _ hp.ne']
    · rwa [← mul_div_assoc, le_div_iff₀ hp]
    · rw [← mul_div_assoc, div_le_iff₀ hp, mul_comm (3*s^2+(2*s-2)*B+1) (d-1)]
      exact high

theorem of_allowed {s B d c : ℤ} (h : General.allowed s B d c) :
    ∃ x : ℚ, Bounds s B d c x := by
  obtain ⟨hs,hb,hd,hl,hh⟩ := h
  unfold General.low at hl
  unfold General.high at hh
  apply choose_x
  · exact_mod_cast hs
  · exact_mod_cast hb
  · exact_mod_cast hd
  · exact_mod_cast sub_nonneg.mp hl
  · exact_mod_cast sub_nonneg.mp hh

theorem Bounds.xpos (h : Bounds s B d c x) : 0 < x :=
  pos_of_mul_pos_right ((show 0 < 6*s-2 by linarith [h.hs]).trans_le h.lower)
    (by linarith [h.hb] : 0 ≤ B+1)

theorem Bounds.xmax (h : Bounds s B d c x) : x ≤ 3*s-1 := by
  apply le_of_mul_le_mul_left _ (show 0 < s+B by linarith [h.hs,h.hb])
  linarith only [h.upper, mul_nonneg (show 0 ≤ s+1 by linarith [h.hs]) (sub_nonneg.mpr h.hb)]

theorem Bounds.last_pair (h : Bounds s B d c x) :
    (2*s+2)*(B+d) ≤ (s+B)*(6*s-2+(d-1)*x) := by
  have E := mul_nonneg (sub_nonneg.mpr h.hs) (show 0 ≤ 6*s+2+4*B by linarith [h.hs,h.hb])
  have h' : 2*s+2 ≤ (s+B)*x := by
    apply le_of_mul_le_mul_left _ (show 0 < B+1 by linarith [h.hb])
    linarith only [E, mul_le_mul_of_nonneg_left h.lower (show 0 ≤ s+B by linarith [h.hs,h.hb])]
  linarith only [E, mul_le_mul_of_nonneg_left h' (sub_nonneg.mpr h.hd)]

#print axioms of_allowed
end Five
