import TNProductCoeff

noncomputable section
namespace Spline
open Matrix Finset Grid
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

theorem grid_mask_nat (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (r m : ℕ) (hr : 0 < r) :
    TN ((Mask r (colors R r m)).submatrix (Nat.cast : ℕ → ℤ) (Nat.cast : ℕ → ℤ)) := by
  have hg : StrictMono (fun j : ℕ => r*j) := fun _ _ h => Nat.mul_lt_mul_of_pos_left h hr
  have ht := tn_grid _ m (tn_fine R m) hg
  intro n a b ha hb
  have he : ((Mask r (colors R r m)).submatrix (Nat.cast : ℕ → ℤ) (Nat.cast : ℕ → ℤ)).submatrix a b =
      ((r : R)^m * m.factorial) •
        ((rows (primitive R m) (fun j => r*j) m).submatrix b a)ᵀ := by
    ext i j
    exact mask_entry R r hr m _ _
  rw [he, det_smul, det_transpose]
  exact mul_nonneg (pow_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _)) _)
    (ht n b a hb ha)

theorem mask_field (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (r m : ℕ) (hr : 0 < r) : TN (Mask r (colors R r m)) := by
  intro n a b ha hb
  let N : ℕ := univ.sup (fun i => (-a i).toNat) + univ.sup (fun j => (-b j).toNat)
  have hN (i : Fin n) : 0 ≤ a i + r*(N : ℤ) ∧ 0 ≤ b i + N := by
    have h1 : (-a i).toNat ≤ N := le_add_right (le_sup (f := fun k => (-a k).toNat) (mem_univ i))
    have h2 : (-b i).toNat ≤ N := le_add_left (le_sup (f := fun k => (-b k).toNat) (mem_univ i))
    have h3 : (N : ℤ) ≤ r*(N : ℤ) := by exact_mod_cast Nat.le_mul_of_pos_left N hr
    omega
  let A := fun i => (a i + r*(N : ℤ)).toNat
  let B := fun i => (b i + (N : ℤ)).toNat
  have hA : StrictMono A := by
    intro i j hij
    have := hN i
    have := ha hij
    unfold A
    omega
  have hB : StrictMono B := by
    intro i j hij
    have := hN i
    have := hb hij
    unfold B
    omega
  have he : (Mask r (colors R r m)).submatrix a b =
      ((Mask r (colors R r m)).submatrix (Nat.cast : ℕ → ℤ) (Nat.cast : ℕ → ℤ)).submatrix A B := by
    ext i j
    simp only [Matrix.submatrix_apply, Mask, A, B, Int.toNat_of_nonneg (hN i).1,
      Int.toNat_of_nonneg (hN j).2]
    congr 1
    ring
  rw [he]
  exact grid_mask_nat R r m hr n A B hA hB

#print axioms mask_field
end Spline
