import TNProductGrid
import Mathlib.Algebra.Group.ForwardDiff

noncomputable section
namespace Spline.Grid
open Finset
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

def step (r : ℕ) (f : ℕ → R) (x : ℕ) := f (x+r) - f x

theorem spaced (r : ℕ) (hr : 0 < r) (f : ℕ → R) (m i : ℕ) :
    ((r : R)^m * m.factorial) * dd f (win (fun j => r*j) m i) =
      (step r)^[m] f (r*i) := by
  induction m generalizing i with
  | zero => simp [win, dd, term]
  | succ m ih =>
    let g := fun j => r*j
    have hg : StrictMono g := fun _ _ h => Nat.mul_lt_mul_of_pos_left h hr
    have hm (j) (h : i ≤ j ∧ j ≤ i+(m+1)) : g j ∈ win g (m+1) i :=
      mem_image_of_mem _ (mem_Icc.mpr h)
    have hd := dd_diff f _ (hm i (by omega)) (hm (i+(m+1)) (by omega))
    rw [(ends hg m i).1, (ends hg m i).2] at hd
    have he : ((r : R)^(m+1) * (m+1).factorial) =
        ((r : R)^m * m.factorial) * ((g (i+(m+1)) : R) - g i) := by
      dsimp [g]
      rw [Nat.factorial_succ]
      push_cast
      ring
    rw [he, mul_assoc, hd, mul_sub, ih, ih, Function.iterate_succ_apply', step, Nat.mul_succ]

def primitive (R : Type*) [Field R] : ℕ → ℕ → ℕ → R
  | 0, l, i => if i = l then 1 else 0
  | m+1, l, i => ∑ j ∈ range i, primitive R m l j

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem step_primitive (r m l : ℕ) : step r (primitive R (m+1) l) =
    fun i => ∑ h ∈ range r, primitive R m l (i+h) := by
  funext i
  simp [step, primitive, sum_range_add]

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem step_sum (r m : ℕ) (f : ℕ → R) (i : ℕ) :
    (step r)^[m] (fun j => ∑ h ∈ range r, f (j+h)) i =
      ∑ h ∈ range r, (step r)^[m] f (i+h) := by
  induction m generalizing i with
  | zero => rfl
  | succ m ih =>
    simp only [Function.iterate_succ_apply', step, ih, ← sum_sub_distrib, add_right_comm i r]

#print axioms spaced
end Spline.Grid
