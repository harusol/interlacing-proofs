import FourColumns
import CombineCanonical

noncomputable section
namespace Four
open Polynomial Combine

/-- The monomial images of the face transform, recovering the carrier counts
from the restriction counts at sizes zero through four. -/
def columns (s B d c : ℤ) (j : Fin 5) : ℤ[X] :=
  transform (recover (faces s B d c)) 4 (X ^ j.val)

theorem columns_eq (s B d c : ℤ) :
    Spline.Lace (columns s B d c) = General.lace (General.table s B d c) := by
  let A := recover (faces s B d c)
  have eq : columns s B d c = fun j : Fin 5 => row A 4 j.val := by
    funext j
    exact on_X A (show j.val ≤ 4 by omega)
  rw [eq, lace_eq (recover_tri _ _) (recover_totals _ _)]

/-- Eight minors of the given infinite matrix, with integer row and column labels. -/
def tested (M : Matrix ℤ ℤ ℤ) : Prop :=
  0 ≤ (M.submatrix ![4,5] ![1,4]).det ∧
  0 ≤ (M.submatrix ![3,4] ![1,2]).det ∧
  0 ≤ (M.submatrix ![1,2] ![2,3]).det ∧
  0 ≤ (M.submatrix ![-1,0,1] ![0,2,3]).det ∧
  0 ≤ (M.submatrix ![-1,0,1] ![0,1,3]).det ∧
  0 ≤ (M.submatrix ![2,3,6,7] ![1,2,3,4]).det ∧
  0 ≤ (M.submatrix ![3,4,5,6] ![1,2,3,4]).det ∧
  0 ≤ (M.submatrix ![-1,0,1,2] ![0,1,2,3]).det

theorem tested_eq (s B d c : ℤ) :
    tested (Spline.Lace (columns s B d c)) ↔ General.eight s B d c := by
  rw [columns_eq]
  rfl

#print axioms columns_eq
#print axioms tested_eq
end Four
