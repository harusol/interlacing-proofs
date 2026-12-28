import KeyLab.Obstruction
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.RingTheory.PowerSeries.Trunc

/-!
From a polynomial on the nonnegative integers to its numerator.
Finite differences are applied to a separately zero-extended sequence.
This makes the coefficients at the top visible as a short sum over the
negative evaluations of the original polynomial.
-/

namespace KeyLab
noncomputable section
open Polynomial Finset fwdDiff

/-- Multiply the ordinary generating series by (1−t)^r. -/
def cleared (Y : ℝ[X]) (r : ℕ) : PowerSeries ℝ :=
  PowerSeries.mk (fun n => Y.eval (n : ℝ)) * (1-PowerSeries.X)^r

/-- Numerator at degree bound d. The truncation is proved lossless below. -/
def numerator (Y : ℝ[X]) (d : ℕ) : ℝ[X] :=
  PowerSeries.trunc (d+1) (cleared Y (d+1))

/-- Numerator at the actual degree. -/
def H (Y : ℝ[X]) : ℝ[X] := numerator Y Y.natDegree

def posEval (Y : ℝ[X]) (x : ℝ) := if x < 0 then 0 else Y.eval x
def negEval (Y : ℝ[X]) (x : ℝ) := if x < 0 then Y.eval x else 0

theorem posEval_zero (Y : ℝ[X]) (r : ℕ) (x : ℝ) (h : x+r < 0) :
    Δ_[1]^[r] (posEval Y) x = 0 := by
  rw [fwdDiff_iter_eq_sum_shift]
  apply sum_eq_zero
  intro i hi
  have hle : (i : ℝ) ≤ r := by exact_mod_cast mem_range_succ_iff.mp hi
  rw [posEval, nsmul_eq_mul, mul_one, if_pos (by linarith : x + i < 0), smul_zero]

theorem negEval_zero (Y : ℝ[X]) (r : ℕ) (x : ℝ) (h : 0 ≤ x) :
    Δ_[1]^[r] (negEval Y) x = 0 := by
  rw [fwdDiff_iter_eq_sum_shift]
  apply sum_eq_zero
  intro i _
  rw [negEval, nsmul_eq_mul, mul_one, if_neg (not_lt_of_ge (add_nonneg h (Nat.cast_nonneg i))),
    smul_zero]

theorem coeff_cleared (Y : ℝ[X]) (r j : ℕ) :
    PowerSeries.coeff j (cleared Y r) = Δ_[1]^[r] (posEval Y) ((j : ℝ) - r) := by
  induction r generalizing j with
  | zero => simp [cleared, posEval]
  | succ r ih =>
    have hs : cleared Y (r+1) = cleared Y r - cleared Y r * PowerSeries.X := by
      rw [cleared, pow_succ, ← mul_assoc, mul_sub, mul_one, cleared]
    rw [hs, map_sub, ih, Function.iterate_succ_apply', fwdDiff,
      show (j : ℝ) - ↑(r+1) + 1 = j - (r : ℝ) by push_cast; ring]
    cases j with
    | zero =>
      rw [PowerSeries.coeff_zero_mul_X, posEval_zero Y r (↑(0 : ℕ) - ↑(r+1)) (by
        push_cast
        linarith)]
    | succ j =>
      rw [PowerSeries.coeff_succ_mul_X, ih]
      push_cast
      ring_nf

theorem coeff_from_negative {Y : ℝ[X]} {d : ℕ} (hY : Y.natDegree ≤ d) (j : ℕ) :
    PowerSeries.coeff j (cleared Y (d+1)) =
      - Δ_[1]^[d+1] (negEval Y) ((j : ℝ) - ↑(d+1)) := by
  have hy : posEval Y + negEval Y = Y.eval := by
    funext x
    simp only [Pi.add_apply, posEval, negEval]
    split <;> simp
  have hz := Polynomial.fwdDiff_iter_eq_zero_of_degree_lt (Nat.lt_succ_of_le hY)
  rw [coeff_cleared, eq_neg_iff_add_eq_zero, ← Pi.add_apply, ← fwdDiff_iter_add, hy, hz]
  rfl

theorem numerator_eq_series {Y : ℝ[X]} {d : ℕ} (hY : Y.natDegree ≤ d) :
    (numerator Y d : PowerSeries ℝ) = cleared Y (d+1) := by
  apply PowerSeries.ext
  intro j
  rw [Polynomial.coeff_coe, numerator, PowerSeries.coeff_trunc]
  split
  · rfl
  · rename_i h
    have hle : (↑(d+1) : ℝ) ≤ j := by exact_mod_cast le_of_not_gt h
    rw [coeff_from_negative hY, negEval_zero _ _ _ (sub_nonneg.mpr hle), neg_zero]

theorem H_spec (Y : ℝ[X]) :
    (H Y : PowerSeries ℝ) =
    PowerSeries.mk (fun n => Y.eval (n : ℝ)) * (1-PowerSeries.X)^(Y.natDegree+1) :=
  numerator_eq_series le_rfl

/-- A(m) = (−1)^d Y(−m−1). -/
def A (Y : ℝ[X]) (d m : ℕ) : ℝ := (-1 : ℝ)^d * Y.eval (-(m : ℝ)-1)

lemma sign_sub {k d : ℕ} (hk : k ≤ d) :
    - (-1 : ℝ) ^ (d+1-k) = (-1 : ℝ) ^ k * (-1 : ℝ) ^ d := by
  rw [← pow_add, show k + d = d+1-k+1+2*k-2 by omega]
  have he : (-1 : ℝ)^(d+1-k+1) = (-1 : ℝ)^(d+1-k) * (-1) := pow_succ _ _
  rw [show d+1-k+1+2*k-2 = k+d by omega]
  calc
    _ = (-1 : ℝ)^(d+1-k+1) := by rw [he]; ring
    _ = (-1 : ℝ)^(d+1-k+1 + 2*k) := by simp [pow_add, pow_mul]
    _ = (-1 : ℝ)^(k+d+2) := by congr 1; omega
    _ = _ := by simp [pow_add]

/-- Triangular formula for EVERY coefficient, with no nonnegativity hypothesis. -/
theorem numerator_high {Y : ℝ[X]} {d m : ℕ} (hY : Y.natDegree ≤ d) (hm : m ≤ d) :
    (numerator Y d).coeff (d-m) =
      ∑ k ∈ range (m+1), (-1 : ℝ)^k * (Nat.choose (d+1) k : ℝ) * A Y d (m-k) := by
  rw [numerator, PowerSeries.coeff_trunc, if_pos (by omega : d-m < d+1),
    coeff_from_negative hY, fwdDiff_iter_eq_sum_shift, ← sum_neg_distrib]
  symm
  refine sum_subset_zero_on_sdiff ?_ ?_ ?_
  · exact range_mono (by omega)
  · intro k hk
    obtain ⟨_, hk⟩ := mem_sdiff.mp hk
    rw [mem_range] at hk
    have hle : (↑(m+1) : ℝ) ≤ k := by exact_mod_cast le_of_not_gt hk
    rw [negEval, nsmul_eq_mul, mul_one, if_neg (by
      rw [Nat.cast_sub hm]
      push_cast at *
      linarith), smul_zero, neg_zero]
  · intro k hk
    have hkm := mem_range_succ_iff.mp hk
    have hkd := hkm.trans hm
    rw [A, negEval, nsmul_eq_mul, mul_one, Nat.cast_sub hm,
      show (d : ℝ) - m - ↑(d+1) + k = -↑(m-k)-1 by rw [Nat.cast_sub hkm]; push_cast; ring,
      if_pos (by linarith [Nat.cast_nonneg (α := ℝ) (m-k)] : -↑(m-k)-1 < (0 : ℝ)),
      zsmul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast,
      ← neg_mul, ← neg_mul, sign_sub hkd]
    ring

/-- The three evaluations in a candidate certificate. -/
def Values (Y : ℝ[X]) (d : ℕ) (v : Triple) : Prop :=
  Y.eval (-1) = 0 ∧ v.a ≠ 0 ∧
  A Y d 1 = v.a ∧ A Y d 2 = v.b ∧ A Y d 3 = v.c

theorem top_of_values {Y : ℝ[X]} {d : ℕ} {v : Triple} (hd : 3 ≤ d)
    (hY : Y.natDegree ≤ d) (h : Values Y d v) :
    Top d (numerator Y d) v := by
  obtain ⟨hzero, hne, h₁, h₂, h₃⟩ := h
  have h₀ : A Y d 0 = 0 := by simp [A, hzero]
  have he₀ := numerator_high hY (m := 0) (by omega)
  have he₁ := numerator_high hY (m := 1) (by omega)
  have he₂ := numerator_high hY (m := 2) (by omega)
  have he₃ := numerator_high hY (m := 3) (by omega)
  norm_num [sum_range_succ, h₀, h₁, h₂, h₃, Nat.cast_choose_two] at he₀ he₁ he₂ he₃
  have hdeg : (numerator Y d).natDegree = d-1 := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · rw [natDegree_le_iff_coeff_eq_zero]
      intro j hj
      rcases eq_or_lt_of_le (show d ≤ j by omega) with rfl | hj'
      · exact he₀
      rw [numerator, PowerSeries.coeff_trunc, if_neg (by omega)]
    · rw [he₁]
      exact_mod_cast hne
  refine ⟨hdeg, ?_, ?_, ?_⟩
  · rw [leadingCoeff, hdeg, he₁]
  · rw [he₂]
    ring
  rw [he₃]
  ring

/-- A positive integer gap rules out interlacing of the actual generating
numerators. No root locations and no coefficient signs need to be supplied. -/
theorem not_interlaces_of_values {Y Z : ℝ[X]} {d : ℕ} {v w : Triple}
    (hd : 3 ≤ d) (hy : Y.natDegree = d) (hz : Z.natDegree = d+1)
    (hv : Values Y d v) (hw : Values Z (d+1) w) (hg : 0 < gap v w) :
    ¬ InterlacesUp (H Y) (H Z) := by
  rw [H, H, hy, hz]
  exact not_interlaces_of_gap hd (top_of_values hd hy.le hv)
    (top_of_values (by omega) hz.le hw) hg

end
end KeyLab
