import CombineRec
import Eight
import SplineLace

noncomputable section
namespace Four
open Polynomial Combine Finset
variable (s B d c : ℤ)

/-- Face counts by cardinality, starting with the empty face. The parameters are
interior vertex counts in sizes 2, 3 and 4, and the middle coefficient of theta. -/
def faces : ℕ → List ℤ
  | 0 => [1]
  | 1 => [1,1]
  | 2 => [1,2+s,1+s]
  | 3 => [1,3+3*s+B,3+6*s+3*B,1+3*s+2*B]
  | 4 =>
    let N := 4+6*s+4*B+d
    let F := General.total s B d c
    let half := N-d-2
    [1,N,N+F+half-1,2*F+half,F]
  | _ => []

/-- Each row of the coefficient table as a polynomial. -/
def poly (M : General.Mat 5) (i : Fin 5) : ℤ[X] :=
  ∑ j : Fin 5, C (M i j) * X ^ j.val

theorem coeff (M : General.Mat 5) (i : Fin 5) (k : ℤ) :
    Spline.coeffZ (poly M i) k =
      if h : 0 ≤ k ∧ k < 5 then M i ⟨k.toNat, by omega⟩ else 0 := by
  by_cases hk : k < 0
  · rw [Spline.coeffZ, if_pos hk, dif_neg (by omega)]
  rw [Spline.coeffZ, if_neg hk, poly, finset_sum_coeff]
  split
  next h =>
    rw [Finset.sum_eq_single_of_mem (⟨k.toNat, by omega⟩ : Fin 5) (mem_univ _)]
    · simp
    · intro b _ hne
      rw [coeff_C_mul_X_pow, if_neg]
      intro he
      apply hne
      apply Fin.ext
      change b.val = k.toNat
      omega
  next h =>
    apply sum_eq_zero
    intro b _
    rw [coeff_C_mul_X_pow, if_neg (by omega)]

theorem lace_poly (M : General.Mat 5) : Spline.Lace (poly M) = General.lace M := by
  ext i k
  rw [Spline.Lace, coeff]
  rfl

variable {s B d c} {A : Counts}

theorem recurrence (ht : Tri A 4) {m j : ℕ} (hm : m ≤ 4) (hj : j < m) :
    row A m (j+1) = row A m j + (X-1)*row A (m-1) j := by
  rw [← diff ht hm hj,add_sub_cancel]

set_option maxHeartbeats 2000000 in
theorem row_formula (ht : Tri A 4) (hf : Totals A (faces s B d c) 4) :
    (fun j : Fin 5 => row A 4 j.val) = poly (General.table s B d c) := by
  have r00 : row A 0 0 = LaceMinor.hPoly 0 (faces s B d c 0) := start hf (by decide)
  have r10 : row A 1 0 = LaceMinor.hPoly 1 (faces s B d c 1) := start hf (by decide)
  have r11 : row A 1 1 = row A 1 0 + (X-1)*row A 0 0 := recurrence ht (by decide) (by decide)
  have r20 : row A 2 0 = LaceMinor.hPoly 2 (faces s B d c 2) := start hf (by decide)
  have r21 : row A 2 1 = row A 2 0 + (X-1)*row A 1 0 := recurrence ht (by decide) (by decide)
  have r22 : row A 2 2 = row A 2 1 + (X-1)*row A 1 1 := recurrence ht (by decide) (by decide)
  have r30 : row A 3 0 = LaceMinor.hPoly 3 (faces s B d c 3) := start hf (by decide)
  have r31 : row A 3 1 = row A 3 0 + (X-1)*row A 2 0 := recurrence ht (by decide) (by decide)
  have r32 : row A 3 2 = row A 3 1 + (X-1)*row A 2 1 := recurrence ht (by decide) (by decide)
  have r33 : row A 3 3 = row A 3 2 + (X-1)*row A 2 2 := recurrence ht (by decide) (by decide)
  have r40 : row A 4 0 = LaceMinor.hPoly 4 (faces s B d c 4) := start hf (by decide)
  have r41 : row A 4 1 = row A 4 0 + (X-1)*row A 3 0 := recurrence ht (by decide) (by decide)
  have r42 : row A 4 2 = row A 4 1 + (X-1)*row A 3 1 := recurrence ht (by decide) (by decide)
  have r43 : row A 4 3 = row A 4 2 + (X-1)*row A 3 2 := recurrence ht (by decide) (by decide)
  have r44 : row A 4 4 = row A 4 3 + (X-1)*row A 3 3 := recurrence ht (by decide) (by decide)
  funext i
  fin_cases i <;>
    norm_num [poly, Fin.sum_univ_succ, General.table, General.total,
      r00, r10, r11, r20, r21, r22, r30, r31, r32, r33, r40, r41, r42, r43, r44,
      faces, LaceMinor.hPoly, Finset.sum_range_succ, ← C_add, ← C_mul] <;> ring

theorem lace_eq (ht : Tri A 4) (hf : Totals A (faces s B d c) 4) :
    Spline.Lace (fun j : Fin 5 => row A 4 j.val) = General.lace (General.table s B d c) := by
  rw [row_formula ht hf, lace_poly]

#print axioms lace_eq
end Four
