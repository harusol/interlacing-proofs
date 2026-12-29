import TNProductMask

/-! Simultaneous sections, with the residue groups in descending order. -/
noncomputable section
namespace Spline
open Finset Polynomial
variable {R : Type*} [CommRing R] {q r : ℕ} [NeZero q] [NeZero r]

/-- For each residue r−1 through 0, keep the input order within the group. -/
def allSections (r : ℕ) (b : R[X]) (P : Fin q → R[X]) (i : Fin (r*q)) : R[X] :=
  sect r (r-1-i.val/q) (b * P ⟨i.val % q, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne q))⟩)

theorem allSections_product (b : R[X]) (P : Fin q → R[X]) :
    LocalProduct (Lace P) (rightFactor r (r-1) b) (Lace (allSections r b P)) := by
  intro x k
  let u := x / (↑(r*q) : ℤ)
  let i := slot (r*q) x
  let j : Fin q := ⟨i.val % q, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne q))⟩
  let v : ℤ := r*u + ↑(i.val/q)
  let t : ℤ := r*k + ↑(r-1 : ℕ)
  have hi : i.val / q < r := (Nat.div_lt_iff_lt_mul
    (Nat.pos_of_ne_zero (NeZero.ne q))).mpr i.isLt
  have he : x = block u i := (block_eta (r*q) x).symm
  have hx : x = block v j := by
    have hc : (↑i.val : ℤ) = ↑(i.val%q) + (q : ℤ)*↑(i.val/q) := by
      exact_mod_cast (Nat.mod_add_div i.val q).symm
    calc
      x = block u i := he
      _ = block v j := by
        simp only [block, v, j, Nat.cast_mul, hc]
        ring
  refine ⟨Icc v t, ?_, ?_⟩
  · intro l hl
    rw [mem_Icc] at hl
    rw [hx, Lace_block]
    change coeffZ (P j) (l-v) * coeffZ b (t-l) = 0
    by_cases h : l < v
    · rw [coeffZ, if_pos (by omega), zero_mul]
    · have hz : coeffZ b (t-l) = 0 := if_pos (by omega)
      rw [hz, mul_zero]
  · have ht : (r : ℤ)*(k-u) + ↑(r-1-i.val/q : ℕ) = t-v := by
      have h : (↑(r-1-i.val/q : ℕ) : ℤ) = ↑(r-1 : ℕ) - ↑(i.val/q) := by
        exact Nat.cast_sub (R := ℤ) (Nat.le_sub_one_of_lt hi)
      rw [h]
      unfold t v
      ring
    conv => lhs; rw [he, Lace_block]
    rw [allSections, coeffZ_sect (lt_of_le_of_lt (Nat.sub_le (r-1) (i.val/q))
      (Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne r)) Nat.one_pos)), ht, coeffZ_mul]
    apply sum_congr rfl
    intro l _
    rw [hx, Lace_block]
    rfl

variable [LinearOrder R] [IsStrictOrderedRing R]

theorem allSections_tn (s : ℕ) (P : Fin q → R[X]) (hp : TN (Lace P)) :
    TN (Lace (allSections r (colors R r s) P)) :=
  hp.localProduct ((mask_all R r s (Nat.pos_of_ne_zero (NeZero.ne r))).rightFactor_of_mask
    (r-1)) (allSections_product _ _)

#print axioms allSections_tn
end Spline
