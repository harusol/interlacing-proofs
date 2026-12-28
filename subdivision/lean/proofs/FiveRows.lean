import StripDefs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

namespace Five
open Matrix Spline

structure Row where
  a : ℚ
  z : ℚ
  b : ℚ

def Row.vec (u : Row) : Fin 3 → ℚ := ![u.a, u.z, u.b]
def Row.flip (u : Row) : Row := ⟨u.b,u.z,u.a⟩
def Row.mass (u : Row) : ℚ := 2*u.a+u.z+2*u.b
def Pos (u : Row) := 0 < u.a ∧ 0 < u.z ∧ 0 < u.b
def Pair (u v : Row) :=
  u.z*v.a ≤ u.a*v.z ∧ u.b*v.a ≤ u.a*v.b ∧ u.b*v.z ≤ u.z*v.b
def triple (u v w : Row) :=
  u.a*v.z*w.b - u.a*v.b*w.z - u.z*v.a*w.b +
    u.z*v.b*w.a + u.b*v.a*w.z - u.b*v.z*w.a

theorem Pos.flip {u : Row} (h : Pos u) : Pos u.flip := ⟨h.2.2,h.2.1,h.1⟩

theorem Pair.flip {u v : Row} (h : Pair u v) : Pair v.flip u.flip := by
  rcases h with ⟨h1,h2,h3⟩
  exact ⟨by simpa [Row.flip, mul_comm] using h3, by simpa [Row.flip, mul_comm] using h2,
    by simpa [Row.flip, mul_comm] using h1⟩

private theorem ratio {a b c d e f : ℚ} (ha : 0 < a) (hc : 0 < c) (he : 0 < e)
    (h1 : b*c ≤ a*d) (h2 : d*e ≤ c*f) : b*e ≤ a*f := by
  apply le_of_mul_le_mul_left _ hc
  linarith only [mul_le_mul_of_nonneg_right h1 he.le, mul_le_mul_of_nonneg_left h2 ha.le]

theorem Pair.trans {u v w : Row} (p : Pair u v) (q : Pair v w)
    (hu : Pos u) (hv : Pos v) (hw : Pos w) : Pair u w :=
  ⟨ratio hu.1 hv.1 hw.1 p.1 q.1, ratio hu.1 hv.1 hw.1 p.2.1 q.2.1,
    ratio hu.2.1 hv.2.1 hw.2.1 p.2.2 q.2.2⟩

theorem tn_of_rows (R : Fin 5 → Row) (h1 : ∀ i, Pos (R i))
    (h2 : ∀ i j, i < j → Pair (R i) (R j))
    (h3 : ∀ i j k, i < j → j < k → 0 ≤ triple (R i) (R j) (R k)) :
    TN (Matrix.of (fun i => (R i).vec)) := by
  intro n r c hr hc
  have hn := Fintype.card_le_of_injective c hc.injective
  simp only [Fintype.card_fin] at hn
  have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases this with rfl|rfl|rfl|rfl
  · simp
  · rw [det_fin_one]
    change 0 ≤ (R (r 0)).vec (c 0)
    obtain ⟨ha,hz,hb⟩ := h1 (r 0)
    generalize c 0 = k
    fin_cases k
    · exact ha.le
    · exact hz.le
    · exact hb.le
  · rw [det_fin_two, sub_nonneg]
    simp only [submatrix_apply, of_apply]
    obtain ⟨ha,hb,hz⟩ := h2 (r 0) (r 1) (hr (by decide))
    have hc' := hc (show (0 : Fin 2) < 1 by decide)
    generalize c 0 = i, c 1 = j at *
    fin_cases i <;> fin_cases j <;> first | exact ha | exact hb | exact hz | exact False.elim (by revert hc'; decide)
  · have hh := hc (show (0 : Fin 3) < 1 by decide)
    have hj := hc (show (1 : Fin 3) < 2 by decide)
    rw [det_fin_three]
    simp only [submatrix_apply, of_apply, show c 0 = 0 by omega, show c 1 = 1 by omega,
      show c 2 = 2 by omega]
    have ht := h3 (r 0) (r 1) (r 2) (hr (by decide)) (hr (by decide))
    unfold triple at ht
    simp [Row.vec]
    linarith only [ht]

end Five
