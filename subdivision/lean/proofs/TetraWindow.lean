import TetraRows

namespace Tetra
open General Spline

/-- Five consecutive coefficients, with zero extension on both sides. -/
def window (a b c d e : ℚ) (k : ℤ) : ℚ :=
  if k = 1 then b else if k = 2 then c else if k = 3 then d else
  if k = 0 then a else if k = 4 then e else 0

private theorem offsets {k : ℤ} (h : 0 ≤ k ∧ k < 5) :
    k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega

private theorem window_off {k : ℤ} (h : ¬ (0 ≤ k ∧ k < 5)) (a b c d e : ℚ) :
    window a b c d e k = 0 := by
  unfold window
  split_ifs <;> first | omega | rfl

private theorem triple_off {k : ℤ} (h : ¬ (1 ≤ k ∧ k ≤ 3)) (a b c : ℚ) :
    triple a b c k = 0 := by
  unfold triple
  split_ifs <;> first | omega | rfl

theorem window_inner (a b c : ℚ) (k : ℤ) : window 0 a b c 0 k = triple a b c k := by
  simp [window, triple]

/-- The first row of a block uses the last row of the preceding block. -/
theorem mix_zero {d J V f e : ℚ} (hf : d*J+V = f) (he : d*V+J = e) (k : ℤ) :
    triple 1 V J (k+1) + d * triple J V 1 k = window 1 f e d 0 k := by
  by_cases h : 0 ≤ k ∧ k < 5
  · rcases offsets h with rfl|rfl|rfl|rfl|rfl <;> norm_num [triple, window]
    all_goals linarith only [hf, he]
  · rw [triple_off (k := k+1) (by omega), triple_off (k := k) (by omega),
      window_off h, mul_zero, add_zero]

/-- The last row uses the first row of the following block. -/
theorem mix_four {d J V f e : ℚ} (hf : d*J+V = f) (he : d*V+J = e) (k : ℤ) :
    d * triple 1 V J k + triple J V 1 (k-1) = window 0 d e f 1 k := by
  by_cases h : 0 ≤ k ∧ k < 5
  · rcases offsets h with rfl|rfl|rfl|rfl|rfl <;> norm_num [triple, window]
    all_goals linarith only [hf, he]
  · rw [triple_off (k := k) (by omega), triple_off (k := k-1) (by omega),
      window_off h, mul_zero, add_zero]

private def coeff (v : Fin 5 → ℤ) (k : ℤ) : ℤ :=
  if h : 0 ≤ k ∧ k < 5 then v ⟨k.toNat, by omega⟩ else 0

def tableRow (M : Mat 5) (r : Fin 5) : ℤ → ℚ :=
  window (M r 0) (M r 1) (M r 2) (M r 3) (M r 4)

theorem lace_row (M : Mat 5) (i j : ℤ) :
    (lace M i j : ℚ) = tableRow M (slot 5 i) (j - i/5) := by
  change (coeff (M (slot 5 i)) (j - i/5) : ℚ) = _
  generalize j - i/5 = k
  by_cases h : 0 ≤ k ∧ k < 5
  · rcases offsets h with rfl|rfl|rfl|rfl|rfl <;> rfl
  · rw [coeff, dif_neg h, tableRow, window_off h, Int.cast_zero]

end Tetra
