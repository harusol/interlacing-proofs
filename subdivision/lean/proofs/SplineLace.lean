import SplineTN
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.Ring

noncomputable section
namespace Spline
open Polynomial
variable {R : Type*} [CommRing R] {q : ℕ} [NeZero q]

def coeffZ (p : R[X]) (d : ℤ) : R := if d < 0 then 0 else p.coeff d.toNat

def slot (q : ℕ) [NeZero q] (x : ℤ) : Fin q :=
  ⟨(x % q).toNat, by
    have h : (0 : ℤ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    have := Int.emod_lt_of_pos x h
    omega⟩

def Lace (P : Fin q → R[X]) : Matrix ℤ ℤ R := fun x k =>
  coeffZ (P (slot q x)) (k - x / q)

def block (u : ℤ) (j : Fin q) : ℤ := q * u + j.val

theorem block_div (u : ℤ) (j : Fin q) : block u j / q = u := by
  have h : (0 : ℤ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  rw [block, add_comm, Int.add_mul_ediv_left _ _ h.ne', Int.ediv_eq_zero_of_lt (by omega)
    (by omega), zero_add]

theorem block_slot (u : ℤ) (j : Fin q) : slot q (block u j) = j := by
  apply Fin.ext
  change (block u j % q).toNat = j.val
  rw [block, add_comm, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
  simp

theorem block_eta (q : ℕ) [NeZero q] (x : ℤ) : block (x / q) (slot q x) = x := by
  have h : (0 : ℤ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  change (q : ℤ) * (x / q) + ↑(x % q).toNat = x
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ h.ne'), add_comm, Int.emod_add_mul_ediv]

theorem Lace_block (P : Fin q → R[X]) (u k : ℤ) (j : Fin q) :
    Lace P (block u j) k = coeffZ (P j) (k - u) := by
  unfold Lace
  rw [block_slot, block_div]

def stride (q r : ℕ) [NeZero q] (x : ℤ) : ℤ := block (r * (x / q)) (slot q x)

theorem stride_block (r : ℕ) (u : ℤ) (j : Fin q) :
    stride q r (block u j) = block (r * u) j := by
  rw [stride, block_slot, block_div]

omit [NeZero q] in
theorem block_lt_of_lt {u v : ℤ} (huv : u < v) (j k : Fin q) : block u j < block v k := by
  have h := mul_le_mul_of_nonneg_left (show u+1 ≤ v by omega) (Int.natCast_nonneg q)
  rw [mul_add, mul_one] at h
  unfold block
  omega

theorem stride_mono (q r : ℕ) [NeZero q] (hr : 0 < r) : StrictMono (stride q r) := by
  intro x y hxy
  rcases lt_trichotomy (x / q) (y / q) with h | h | h
  · exact block_lt_of_lt (mul_lt_mul_of_pos_left h (by omega : (0 : ℤ) < r)) _ _
  · have h' : block (x / q) (slot q x) < block (y / q) (slot q y) := by
      rwa [block_eta, block_eta]
    rw [h, block, block, add_lt_add_iff_left] at h'
    unfold stride block
    rwa [h, add_lt_add_iff_left]
  · have hh := block_lt_of_lt h (slot q y) (slot q x)
    rw [block_eta, block_eta] at hh
    exact False.elim (not_lt_of_ge hh.le hxy)

def Mask (r : ℕ) (b : R[X]) : Matrix ℤ ℤ R := fun l i => coeffZ b (l - r*i)

def rightFactor (r a : ℕ) (b : R[X]) : Matrix ℤ ℤ R := fun l k => coeffZ b (r*k + a - l)

theorem TN.rightFactor_of_mask [LinearOrder R] {r : ℕ} {b : R[X]} (h : TN (Mask r b)) (a : ℕ) :
    TN (rightFactor r a b) := by
  have heq : rightFactor r a b = (Mask r b).submatrix (fun l => (a : ℤ)-l) (fun k => -k) := by
    ext l k
    simp only [rightFactor, Mask, Matrix.submatrix_apply]
    congr 1
    ring
  rw [heq]
  exact h.reverse (fun _ _ hlt => by omega) (fun _ _ hlt => by omega)

#print axioms Lace_block
#print axioms stride_mono
#print axioms TN.rightFactor_of_mask
end Spline
