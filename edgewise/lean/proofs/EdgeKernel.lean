import TNProductField
import SplineCommon
import Mathlib.Basic.Real.Basic

/-! Simultaneous sections with a relative shift, in the natural-index Hurwitz convention. -/
noncomputable section
namespace Edge
open Polynomial Finset Spline

def T (r s d : ℕ) (p : ℝ[X]) : ℝ[X] :=
  sect r 0 (X^d * (colors ℝ r s * p))

/-- Even rows start with q. Odd rows start with p one column later. -/
def H (p q : ℝ[X]) : Matrix ℕ ℕ ℝ := fun i j =>
  if i % 2 = 0 then coeffZ q ((j : ℤ) - ↑(i/2))
  else coeffZ p ((j : ℤ) - ↑(i/2+1))

theorem evenH (p q : ℝ[X]) (u k : ℕ) :
    H p q (2*u) k = coeffZ q ((k : ℤ)-u) := by
  simp only [H, ite_eq_left (show 2*u % 2 = 0 by omega), show 2*u/2 = u by omega]

theorem oddH (p q : ℝ[X]) (u k : ℕ) :
    H p q (2*u+1) k = coeffZ p ((k : ℤ)-↑(u+1)) := by
  simp only [H, ite_eq_right (show (2*u+1) % 2 ≠ 0 by omega), show (2*u+1)/2 = u by omega]

def pick (r d i : ℕ) : ℕ :=
  if i % 2 = 0 then r*i + 2*d else r*(i+1)-1

theorem pick_even (r d u : ℕ) : pick r d (2*u) = 2*(r*u+d) := by
  rw [pick, ite_eq_left (by omega)]
  ring

theorem pick_odd {r : ℕ} (hr : 0 < r) (d u : ℕ) :
    pick r d (2*u+1) = 2*(r*(u+1)-1)+1 := by
  rw [pick, ite_eq_right (by omega), show r*(2*u+1+1) = 2*(r*(u+1)) by ring]
  rw [Nat.mul_succ]
  omega

theorem pick_mono {r d : ℕ} (hd : d < r) : StrictMono (pick r d) := by
  have hr : 0 < r := by omega
  apply strictMono_nat_of_lt_succ
  intro i
  obtain ⟨u,rfl|rfl⟩ := Nat.even_or_odd' i
  · rw [pick_even, pick_odd hr, Nat.mul_succ]
    omega
  · rw [pick_odd hr, show 2*u+1+1 = 2*(u+1) by omega, pick_even]
    rw [Nat.mul_succ]
    omega

def D (r s : ℕ) : Matrix ℕ ℕ ℝ :=
  (rightFactor r 0 (colors ℝ r s)).submatrix Nat.cast Nat.cast

theorem d_tn {r : ℕ} (hr : 0 < r) (s : ℕ) : TN (D r s) :=
  ((mask_field ℝ r s hr).rightFactor_of_mask 0).select
    (fun _ _ h => Int.ofNat_lt.mpr h) (fun _ _ h => Int.ofNat_lt.mpr h)

theorem shift_coeff (p : ℝ[X]) (d : ℕ) (k : ℤ) :
    coeffZ (X^d*p) k = coeffZ p (k-d) := by
  by_cases h : (d : ℤ) ≤ k
  · obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le (show d ≤ k.toNat by omega)
    rw [coeffZ, ite_eq_right (by omega), coeffZ, ite_eq_right (by omega), hm,
      Nat.add_comm, coeff_X_pow_mul, show (k - ↑d).toNat = m by omega]
  · rw [coeffZ, coeffZ, ite_eq_left (show k-↑d < 0 by omega)]
    split
    · rfl
    · rw [mul_comm, coeff_mul_X_pow', ite_eq_right (by omega)]

theorem entry {r : ℕ} (hr : 0 < r) (s d u k : ℕ) (p : ℝ[X]) :
    coeffZ (T r s d p) ((k : ℤ)-u) =
      ∑ l ∈ Icc (r*u+d) (r*k), coeffZ p ((l : ℤ)-↑(r*u+d)) * D r s l k := by
  rw [T, coeffZ_sect hr, shift_coeff,
    show (r : ℤ)*(k-u)+↑(0 : ℕ)-d = ↑(r*k : ℕ)-↑(r*u+d : ℕ) by push_cast; ring,
    coeffZ_mul]
  symm
  refine sum_bij (fun l _ => (l : ℤ)) ?_ ?_ ?_ ?_
  · intro l hl
    simpa only [mem_Icc, Int.ofNat_le] using hl
  · intro i _ j _ h
    exact Int.ofNat_injective h
  · intro l hl
    rw [mem_Icc] at hl
    exact ⟨l.toNat, mem_Icc.mpr (by omega), by omega⟩
  · intro l _
    simp only [D, Matrix.submatrix_apply, rightFactor, Nat.cast_zero, add_zero, Nat.cast_mul]

/-- The right factor is the same for both rows. The shift changes only the row selection. -/
theorem shifted_product {r : ℕ} (hr : 0 < r) (s d : ℕ) (p q : ℝ[X]) :
    LocalProduct ((H p q).submatrix (pick r d) id) (D r s)
      (H (T r s 0 p) (T r s d q)) := by
  intro i k
  have out (f : ℝ[X]) (v l : ℕ) (hl : l ∉ Icc v (r*k)) :
      coeffZ f ((l : ℤ)-v) * D r s l k = 0 := by
    rw [mem_Icc] at hl
    by_cases h : l < v
    · rw [coeffZ, ite_eq_left (by omega), zero_mul]
    · have e : D r s l k = 0 := by
        simp only [D, Matrix.submatrix_apply, rightFactor, Nat.cast_zero, add_zero, coeffZ]
        rw [← Nat.cast_mul, ite_eq_left (by omega)]
      rw [e, mul_zero]
  obtain ⟨u,rfl|rfl⟩ := Nat.even_or_odd' i
  · refine ⟨Icc (r*u+d) (r*k), ?_, ?_⟩
    · intro l hl
      rw [Matrix.submatrix_apply, id_eq, pick_even, evenH]
      exact out q _ _ hl
    · simp only [evenH, Matrix.submatrix_apply, pick_even, id_eq, entry hr]
  · have e : r*(u+1)-1+1 = r*(u+1) := Nat.sub_add_cancel (Nat.mul_pos hr (Nat.succ_pos u))
    refine ⟨Icc (r*(u+1)) (r*k), ?_, ?_⟩
    · intro l hl
      rw [Matrix.submatrix_apply, id_eq, pick_odd hr, oddH, e]
      exact out p _ _ hl
    · simp only [oddH, Matrix.submatrix_apply, pick_odd hr, id_eq, e, entry hr, add_zero]

theorem shifted_tn {p q : ℝ[X]} {r d : ℕ} (s : ℕ) (hd : d < r) (h : TN (H p q)) :
    TN (H (T r s 0 p) (T r s d q)) :=
  (h.select (pick_mono hd) strictMono_id).localProduct (d_tn (by omega) s)
    (shifted_product (by omega) s d p q)

#print axioms shifted_tn
end Edge
