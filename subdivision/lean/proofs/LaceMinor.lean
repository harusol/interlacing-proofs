import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

noncomputable section
namespace LaceMinor
open Polynomial

/-- Integer indexing, including the extension by zero on the left. -/
def coeffZ (p : ℤ[X]) (d : ℤ) : ℤ := if d < 0 then 0 else p.coeff d.toNat

def lace (P : Fin 5 → ℤ[X]) : Matrix ℤ ℤ ℤ := fun r k =>
  coeffZ (P ⟨(r % 5).toNat, by omega⟩) (k - r / 5)

theorem lace_block (P : Fin 5 → ℤ[X]) (u k : ℤ) (j : Fin 5) :
    lace P (5*u + j.val) k = coeffZ (P j) (k-u) := by
  change coeffZ (P ⟨_, _⟩) (k - (5*u + j.val) / 5) = _
  congr 1
  · congr 1
    apply Fin.ext
    simp only
    omega
  · omega

def TN (A : Matrix ℤ ℤ ℤ) : Prop :=
  ∀ (n : ℕ) (r c : Fin n → ℤ), StrictMono r → StrictMono c →
    0 ≤ (A.submatrix r c).det

/-- Counts indexed by cardinality, including the empty face. -/
def faces : ℕ → List ℤ
  | 0 => [1]
  | 1 => [1, 1]
  | 2 => [1, 4, 3]
  | 3 => [1, 12, 24, 13]
  | 4 => [1, 30, 113, 142, 58]
  | _ => []

def hPoly (m : ℕ) (f : List ℤ) : ℤ[X] :=
  ∑ i ∈ Finset.range (m+1), C (f[i]?.getD 0) * X^i * (1-X)^(m-i)

def h (m : ℕ) : ℤ[X] := hPoly m (faces m)

theorem h0 : h 0 = 1 := by
  norm_num [h, hPoly, faces, Finset.sum_range_succ]

theorem h1 : h 1 = 1 := by
  norm_num [h, hPoly, faces, Finset.sum_range_succ]

theorem h2 : h 2 = 1 + 2*X := by
  norm_num [h, hPoly, faces, Finset.sum_range_succ]
  ring

theorem h3 : h 3 = 1 + 9*X + 3*X^2 := by
  norm_num [h, hPoly, faces, Finset.sum_range_succ]
  ring

theorem h4 : h 4 = 1 + 26*X + 29*X^2 + 2*X^3 := by
  norm_num [h, hPoly, faces, Finset.sum_range_succ]
  ring

def p (m : ℕ) : ℕ → ℤ[X]
  | 0 => h m
  | j+1 => p m j + (X-1) * p (m-1) j

theorem p_diff (m j : ℕ) : p m (j+1) - p m j = (X-1) * p (m-1) j := by
  rw [p, add_sub_cancel_left]

def rows (j : Fin 5) : ℤ[X] := p 4 j.val

theorem p11 : p 1 1 = X := by
  norm_num [p, h1, h0]

def table : Matrix (Fin 5) (Fin 5) ℤ :=
  !![1, 26, 29,  2, 0;
     0, 18, 35,  5, 0;
     0, 10, 38, 10, 0;
     0,  5, 35, 18, 0;
     0,  2, 29, 26, 1]

def pack (a : Fin 5 → ℤ) : ℤ[X] :=
  C (a 0) + C (a 1)*X + C (a ⟨2, by decide⟩)*X^2 +
    C (a ⟨3, by decide⟩)*X^3 + C (a ⟨4, by decide⟩)*X^4

theorem rows_eq (j : Fin 5) : rows j = pack (table j) := by
  fin_cases j <;> norm_num [rows, p, h0, h1, h2, h3, h4, pack, table] <;> ring

theorem coeff_table (j d : Fin 5) : (rows j).coeff d.val = table j d := by
  rw [rows_eq]
  simp only [pack, coeff_add, coeff_C, coeff_C_mul_X, coeff_C_mul_X_pow]
  fin_cases d <;> norm_num

theorem coeff_high (j : Fin 5) (d : ℕ) (hd : 5 ≤ d) : (rows j).coeff d = 0 := by
  rw [rows_eq]
  simp only [pack, coeff_add, coeff_C, coeff_C_mul_X, coeff_C_mul_X_pow]
  split_ifs <;> omega

def lookup (a : Fin 5 → ℤ) (d : ℤ) : ℤ :=
  if hd : 0 ≤ d ∧ d < 5 then a ⟨d.toNat, by omega⟩ else 0

theorem coeff_lookup (j : Fin 5) (d : ℤ) : coeffZ (rows j) d = lookup (table j) d := by
  unfold coeffZ lookup
  split_ifs with hn hd hd
  · omega
  · rfl
  · exact coeff_table j ⟨d.toNat, by omega⟩
  · exact coeff_high j _ (by omega)

theorem lace_lookup (r k : ℤ) : lace rows r k =
    lookup (table ⟨(r % 5).toNat, by omega⟩) (k - r / 5) :=
  coeff_lookup _ _

def rowMap (i : Fin 4) : ℤ := 3 + i.val
def colMap (i : Fin 4) : ℤ := 1 + i.val

theorem row_mono : StrictMono rowMap := by
  intro i j hij
  unfold rowMap
  omega

theorem col_mono : StrictMono colMap := by
  intro i j hij
  unfold colMap
  omega

def witness : Matrix (Fin 4) (Fin 4) ℤ :=
  !![5, 35, 18, 0;
     2, 29, 26, 1;
     1, 26, 29, 2;
     0, 18, 35, 5]

theorem submatrix_eq : (lace rows).submatrix rowMap colMap = witness := by
  ext i j
  rw [Matrix.submatrix_apply, lace_lookup]
  fin_cases i <;> fin_cases j <;> rfl

theorem det_witness : witness.det = -232 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply]
  decide

theorem det_minor : ((lace rows).submatrix rowMap colMap).det = -232 := by
  rw [submatrix_eq, det_witness]

theorem lace_not_TN : ¬ TN (lace rows) := by
  intro htn
  have hn := htn 4 rowMap colMap row_mono col_mono
  rw [det_minor] at hn
  norm_num at hn

/-- Interface for a subdivision formula: only entries with j ≤ m ≤ 4 matter. -/
theorem not_TN_of_recurrence (P : ℕ → ℕ → ℤ[X])
    (base : ∀ m ≤ 4, P m 0 = h m)
    (step : ∀ m ≤ 4, ∀ j < m, P m (j+1) - P m j = (X-1) * P (m-1) j) :
    ¬ TN (lace (fun j => P 4 j.val)) := by
  have agree (m j : ℕ) (hm : m ≤ 4) (hj : j ≤ m) : P m j = p m j := by
    induction j generalizing m with
    | zero => exact base m hm
    | succ j ih =>
      rw [sub_eq_iff_eq_add.mp (step m hm j hj), ih m hm (by omega),
        ih (m-1) (by omega) (by omega), add_comm, p]
  have he : (fun j : Fin 5 => P 4 j.val) = rows := by
    funext j
    exact agree 4 j.val (by decide) (by omega)
  rw [he]
  exact lace_not_TN

#print axioms not_TN_of_recurrence
#print axioms det_minor
#print axioms lace_not_TN
#print axioms submatrix_eq
#print axioms lace_block
#print axioms p_diff
end LaceMinor
