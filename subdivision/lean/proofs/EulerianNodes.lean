import KnotsJets
import EulerianDiff

noncomputable section
namespace Spline.Eulerian
open Knots Multiset
variable {R : Type*} [Field R] [LinearOrder R]

/-- Normalized difference as the jump of two adjacent differences. -/
theorem adjacent (J : R → ℕ → R) (g : ℤ → R) (i : ℤ) (m : ℕ) :
    (g (i+m) - g i) * diff J (window g i (m+1)) =
    diff J (window g (i+1) m) - diff J (window g i m) := by
  have ha : g i ∈ window g i (m+1) := mem_cons_self _ _
  have hb : g (i+m) ∈ window g i (m+1) := by rw [snoc]; exact mem_cons_self _ _
  rw [← diff_pair J _ ha hb]
  congr 2
  · rw [window, erase_cons_head]
  · rw [snoc, erase_cons_head]

def lattice (R : Type*) [Field R] : ℤ → R := Int.cast

theorem equal_spacing (J : R → ℕ → R) (i : ℤ) (m : ℕ) :
    (m.factorial : R) * diff J (window (lattice R) i (m+1)) =
    (fwdDiff (1 : ℤ))^[m] (fun x : ℤ => J x 0) i := by
  induction m generalizing i with
  | zero =>
    rw [window, window, pure_cons _ _ _ (by simp)]
    simp [lattice]
  | succ m ih =>
    have he : lattice R (i + ↑(m+1)) - lattice R i = (↑(m+1 : ℕ) : R) := by
      simp [lattice]
    rw [Nat.factorial_succ, Nat.cast_mul, mul_comm _ (m.factorial : R), mul_assoc,
      ← he, adjacent, mul_sub, ih, ih, Function.iterate_succ_apply']
    rfl

theorem normalized (J : R → ℕ → R) (i : ℤ) (n : ℕ) :
    (n.factorial : R) * basis J (lattice R) n i =
    (fwdDiff (1 : ℤ))^[n+1] (fun x : ℤ => J x 0) i := by
  rw [← equal_spacing, basis, ← mul_assoc, Nat.factorial_succ, Nat.cast_mul]
  simp [lattice, add_assoc, mul_comm]

#print axioms normalized
end Spline.Eulerian
