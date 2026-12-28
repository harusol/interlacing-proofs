import TetraWindow

namespace Tetra
open General Spline Five

private theorem slot_of_mod {i : ℤ} {r : Fin 5} (h : i % 5 = r.val) : slot 5 i = r := by
  apply Fin.ext
  change (i % 5).toNat = r.val
  rw [h, Int.toNat_natCast]

variable {s B d c : ℤ} {x : ℚ}

/-- Entry at the start of a five-row block, including the shift to the preceding block. -/
private theorem start (h : Bounds s B d c x) (i j : ℤ) (hi : i % 5 = 0) :
    (lace (table s B d c) i j : ℚ) = Strip.join d (Strip.spread (localH s B d x)) i j := by
  have hr : slot 5 i = 0 := slot_of_mod hi
  have hl : slot 5 (i-1) = 4 := slot_of_mod (by change (i-1) % 5 = 4; omega)
  have hk : j - (i-1)/5 = j - i/5 + 1 := by omega
  rw [lace_row, Strip.join, if_neg (by omega), if_pos hi, spread_row, spread_row,
    hk, hl, hr, row_four h.hd, row_zero h.hd]
  obtain ⟨hf, he⟩ := join_coeffs h
  rw [mix_zero hf he]
  simp [tableRow, table]

/-- Entry at the end of a block, shifting the first row of the next block. -/
private theorem finish (h : Bounds s B d c x) (i j : ℤ) (hi : i % 5 = 4) :
    (lace (table s B d c) i j : ℚ) = Strip.join d (Strip.spread (localH s B d x)) i j := by
  have hl : slot 5 i = 4 := slot_of_mod hi
  have hr : slot 5 (i+1) = 0 := slot_of_mod (by change (i+1) % 5 = 0; omega)
  have hk : j - (i+1)/5 = j - i/5 - 1 := by omega
  rw [lace_row, Strip.join, if_pos hi, spread_row, spread_row,
    hk, hl, hr, row_four h.hd, row_zero h.hd]
  obtain ⟨hf, he⟩ := join_coeffs h
  rw [mix_four hf he]
  simp [tableRow, table]

/-- Equality on the entire integer lattice, not just on a truncation. -/
theorem factor (h : Bounds s B d c x) :
    (lace (table s B d c)).map (Int.castRingHom ℚ) =
      Strip.join d (Strip.spread (localH s B d x)) := by
  ext i j
  change (lace (table s B d c) i j : ℚ) = _
  by_cases h₀ : i % 5 = 0
  · exact start h i j h₀
  by_cases h₄ : i % 5 = 4
  · exact finish h i j h₄
  rw [lace_row, Strip.join, if_neg h₄, if_neg h₀, spread_row]
  have hr : slot 5 i = 1 ∨ slot 5 i = 2 ∨ slot 5 i = 3 := by
    rcases (show i % 5 = 1 ∨ i % 5 = 2 ∨ i % 5 = 3 by omega) with hi|hi|hi
    · exact .inl (slot_of_mod hi)
    · exact .inr (.inl (slot_of_mod hi))
    · exact .inr (.inr (slot_of_mod hi))
  rcases hr with hi|hi|hi
  · rw [hi, row_one h]
    simp [tableRow, table, window_inner]
  · rw [hi, row_two h]
    simp [tableRow, table, window_inner]
  · rw [hi, row_three h]
    simp [tableRow, table, window_inner]

#print axioms factor
end Tetra
