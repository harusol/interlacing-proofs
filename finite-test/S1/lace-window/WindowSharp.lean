import WindowCriterion
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-! Sharpness at size four for the same transformation as the geometric
counterexample. No order-three minor anywhere in the infinite matrix fails. -/
noncomputable section
namespace LaceWindow.Tetra
open Matrix Polynomial Spline

def p : ℕ → ℕ → ℚ[X]
  | 0, 0 => 1
  | 1, 0 => 1
  | 1, 1 => X
  | 2, 0 => 1 + C 2*X
  | 2, 1 => C 3*X
  | 2, 2 => C 2*X + X^2
  | 3, 0 => 1 + C 9*X + C 3*X^2
  | 3, 1 => C 8*X + C 5*X^2
  | 3, 2 => C 5*X + C 8*X^2
  | 3, 3 => C 3*X + C 9*X^2 + X^3
  | 4, 0 => 1 + C 26*X + C 29*X^2 + C 2*X^3
  | 4, 1 => C 18*X + C 35*X^2 + C 5*X^3
  | 4, 2 => C 10*X + C 38*X^2 + C 10*X^3
  | 4, 3 => C 5*X + C 35*X^2 + C 18*X^3
  | 4, 4 => C 2*X + C 29*X^2 + C 26*X^3 + X^4
  | _, _ => 0

theorem valid : Data 4 p := by
  constructor
  · rfl
  · intro m hm
    interval_cases m <;> norm_num [p]
  · intro m hm
    interval_cases m <;> simp only [p] <;> compute_degree!
  · intro m hm
    interval_cases m <;> norm_num [p]
  · intro m hm j hj
    interval_cases m <;> interval_cases j <;> norm_num [p, map_ofNat] <;> ring

def W : Matrix (Fin 8) (Fin 4) ℤ :=
  !![18,35,5,0; 10,38,10,0; 5,35,18,0; 2,29,26,1;
     1,26,29,2; 0,18,35,5; 0,10,38,10; 0,5,35,18]

private theorem W_eq : window p 4 = W.map (Int.castRingHom ℚ) := by
  ext i j
  change coeffZ (p 4 (((i.val : ℤ)+1)%5).toNat) (j.val+1-((i.val : ℤ)+1)/5) =
    (W i j : ℚ)
  fin_cases i <;> fin_cases j <;>
    norm_num [p, coeffZ, W, coeff_add, coeff_C_mul_X, coeff_C_mul_X_pow, coeff_X_pow,
      coeff_X, coeff_one, show Int.toNat 2 = 2 by rfl, show Int.toNat 3 = 3 by rfl,
      show Int.toNat 4 = 4 by rfl]

private theorem first : ∀ i a, 0 ≤ W i a := by decide +kernel

private theorem second : ∀ i j, i < j → ∀ a b, a < b →
    0 ≤ W i a * W j b - W i b * W j a := by decide +kernel

set_option maxHeartbeats 2000000 in
private theorem third : ∀ i j k, i < j → j < k → ∀ a b c, a < b → b < c →
    0 ≤ W i a * W j b * W k c - W i a * W j c * W k b -
        W i b * W j a * W k c + W i b * W j c * W k a +
        W i c * W j a * W k b - W i c * W j b * W k a := by decide +kernel

private theorem small (m : ℕ) (hm : m ≤ 3) (r : Fin m → Fin 8) (c : Fin m → Fin 4)
    (hr : StrictMono r) (hc : StrictMono c) : 0 ≤ (W.submatrix r c).det := by
  interval_cases m
  · simp
  · rw [det_fin_one]; exact first _ _
  · rw [det_fin_two]
    exact second _ _ (hr (show 0 < 1 by decide)) _ _ (hc (show 0 < 1 by decide))
  · rw [det_fin_three]
    exact third _ _ _ (hr (show 0 < 1 by decide)) (hr (show 1 < 2 by decide))
      _ _ _ (hc (show 0 < 1 by decide)) (hc (show 1 < 2 by decide))

theorem through_three : Through 3 (Lace (rows p 4)) := by
  rw [through_iff valid (by decide), W_eq]
  intro m hm r c hr hc
  change 0 ≤ ((Int.castRingHom ℚ).mapMatrix (W.submatrix r c)).det
  rw [← RingHom.map_det, Int.coe_castRingHom]
  change (0:ℚ) ≤ ((W.submatrix r c).det : ℚ)
  exact_mod_cast small m hm r c hr hc

private theorem fourth : (W.submatrix ![2,3,4,5] id).det = -232 := by
  rw [det_succ_row_zero, Fin.sum_univ_four]
  simp only [det_fin_three, submatrix_apply, id_eq]
  decide +kernel

theorem fails_four : ¬ Through 4 (Lace (rows p 4)) := by
  rw [through_iff valid (by decide), W_eq]
  intro ht
  have hr : StrictMono (![2,3,4,5] : Fin 4 → Fin 8) := by
    rw [Fin.strictMono_iff_lt_succ]; decide
  have hh := ht 4 le_rfl _ id hr strictMono_id
  change 0 ≤ ((Int.castRingHom ℚ).mapMatrix (W.submatrix ![2,3,4,5] id)).det at hh
  rw [← RingHom.map_det, fourth] at hh
  norm_num at hh

#print axioms through_three
#print axioms fails_four
end LaceWindow.Tetra
