import SplineDiff
import SplineJump
import SplineChain

noncomputable section
namespace Spline
open Matrix Polynomial
variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
  {n r : ℕ}

/-- Edgewise after ordinary barycentric, in the coefficient conventions of §6.3. -/
def colored (R : Type*) [CommRing R] (n r : ℕ) : Fin (n+1) → R[X] :=
  sample r 0 (colors R r n) (ordinary R n)

/-- Conditional on the two independent refinement inputs: the Bernstein
coefficients of the scaled cardinal spline, and the geometric-power mask. -/
theorem colored_of_TN (hr : 0 < r) {A : Matrix ℤ ℤ R}
    (hA : BernsteinData n A) (ht : TN A) (hb : TN (Mask r (colors R r n))) :
    TN (Lace (colored R n r)) :=
  (ordinary_spec R n).colored hr hA ht hb

/-- Entrywise version, with no positivity assumptions about determinants.
A uses the n! scaling; D has its column origin at r*i and uses the
normalization for which its finite-difference polynomial is (1-X^r)^n. -/
theorem colored_of_refinements (hr : 0 < r) {A D : Matrix ℤ ℤ R}
    (hA : BernsteinData n A) (hD : JumpData r n D)
    (ha : LocalRefinement A) (hd : LocalRefinement D) :
    TN (Lace (colored R n r)) := by
  apply colored_of_TN hr hA ha.tn
  rw [← hD.eq_mask]
  exact hd.tn

/-- A separate interface to the actual h-transform. -/
theorem question63_of_entries (hr : 0 < r) (Q : Fin (n+1) → R[X])
    (hQ : ∀ j k, (Q j).coeff k = (colors R r n * ordinary R n j).coeff (r*k))
    {A D : Matrix ℤ ℤ R} (hA : BernsteinData n A) (hD : JumpData r n D)
    (ha : LocalRefinement A) (hd : LocalRefinement D) : TN (Lace Q) := by
  have he : Q = colored R n r := by
    funext j
    ext k
    rw [hQ, colored, sample, coeff_sect hr, Nat.add_zero]
  rw [he]
  exact colored_of_refinements hr hA hD ha hd

#print axioms colored_of_TN
#print axioms colored_of_refinements
#print axioms question63_of_entries
end Spline
