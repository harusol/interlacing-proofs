import SplineDiff

noncomputable section
namespace Spline.Eulerian
open Finset Polynomial
variable {R : Type*} [CommRing R]

/-- Power sequence with a hard left cutoff, also for exponent zero. -/
def powers (R : Type*) [CommRing R] (n j : ℕ) (d : ℤ) : R :=
  if d < 0 then 0 else (d : R)^j * ((d : R)+1)^(n-j)

theorem binomial (R : Type*) [CommRing R] (n : ℕ) (j : Fin (n+1)) (d : ℤ) :
    coeffZ (ordinary R n j) d = ∑ a ∈ range (n+2),
      ((-1 : R)^a * (n+1).choose a) * powers R n j.val (d-a) := by
  rw [(ordinary_spec R n).entry, ordinaryCoeff, active, sum_filter]
  apply sum_congr rfl
  intro a _
  by_cases ha : (a : ℤ) ≤ d
  · rw [if_pos ha, powers, if_neg (by omega)]
    rfl
  · rw [if_neg ha, powers, if_pos (by omega), mul_zero]

#print axioms binomial

theorem difference (R : Type*) [CommRing R] (n : ℕ) (j : Fin (n+1)) (d : ℤ) :
    coeffZ (ordinary R n j) d =
    (fwdDiff (1 : ℤ))^[n+1] (powers R n j.val) (d - (n+1)) := by
  rw [binomial, ← Finset.sum_range_reflect, fwdDiff_iter_eq_sum_shift]
  apply sum_congr rfl
  intro k hk
  have hkn := Nat.le_of_lt_succ (mem_range.mp hk)
  rw [show n+2-1-k = n+1-k by omega, Nat.choose_symm hkn, zsmul_eq_mul,
    nsmul_eq_mul, mul_one, show d - ↑(n+1-k) = d - (n+1) + (k : ℤ) by omega]
  push_cast
  rfl

#print axioms difference
end Spline.Eulerian
