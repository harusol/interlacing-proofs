import EulerianTN

noncomputable section
namespace Spline.Eulerian
open Finset Polynomial
variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
  {n r : ℕ}

/-- Apply Athanasiadis's (8) and (9), written coefficientwise, to the columns
of the two transformations. Formula (8) is multiplied by (1-X)^(n+1).
No spline, refinement, root or minor hypothesis is required. -/
theorem from_subdivision_formulas (hr : 0 < r) (P Q : Fin (n+1) → R[X])
    (h8 : ∀ j (k : ℕ), (P j).coeff k = ∑ a ∈ range (n+2),
      ((-1 : R)^a * (n+1).choose a) *
      (if (k : ℤ)-a < 0 then 0 else
        ((k : R)-a)^j.val * ((k : R)-a+1)^(n-j.val)))
    (h9 : ∀ j (k : ℕ), (Q j).coeff k =
      (((∑ a ∈ range r, (X : R[X])^a)^n) * P j).coeff (r*k)) :
    Q = colored R n r ∧ TN (Lace Q) := by
  have hp : P = ordinary R n := by
    funext j
    ext k
    have h := binomial R n j k
    simp only [coeffZ, Int.toNat_natCast,
      powers, Int.cast_sub, Int.cast_natCast] at h
    exact (h8 j k).trans h.symm
  have hq : Q = colored R n r := by
    funext j
    ext k
    rw [h9, hp, colored, sample, coeff_sect hr, Nat.add_zero]
    rfl
  exact ⟨hq, hq.symm ▸ colored_all R n hr⟩

#print axioms from_subdivision_formulas
end Spline.Eulerian
