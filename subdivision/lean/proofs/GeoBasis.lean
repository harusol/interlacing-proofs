import GeoMeet
import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases

namespace Geo
noncomputable section

def ids (t : Tet) : Fin 4 → Nat := ![t.1, t.2.1, t.2.2.1, t.2.2.2]

def mat (t : Tet) : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of (pos ∘ ids t)

def row (p : Point) : Space := fun j => coord p j.val

set_option maxHeartbeats 500000

def minorR (a b c d e f g h i : ℝ) := a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)

theorem abstract_det (A : Matrix (Fin 4) (Fin 4) ℝ) : A.det =
    A 0 0 * minorR (A 1 1) (A 1 2) (A 1 3) (A 2 1) (A 2 2) (A 2 3) (A 3 1) (A 3 2) (A 3 3) -
    A 0 1 * minorR (A 1 0) (A 1 2) (A 1 3) (A 2 0) (A 2 2) (A 2 3) (A 3 0) (A 3 2) (A 3 3) +
    A 0 2 * minorR (A 1 0) (A 1 1) (A 1 3) (A 2 0) (A 2 1) (A 2 3) (A 3 0) (A 3 1) (A 3 3) -
    A 0 3 * minorR (A 1 0) (A 1 1) (A 1 2) (A 2 0) (A 2 1) (A 2 2) (A 3 0) (A 3 1) (A 3 2) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, minorR,
    show (0 : Fin 4).succAbove 0 = 1 from rfl, show (0 : Fin 4).succAbove 1 = 2 from rfl,
    show (0 : Fin 4).succAbove 2 = 3 from rfl, show (1 : Fin 4).succAbove 0 = 0 from rfl,
    show (1 : Fin 4).succAbove 1 = 2 from rfl, show (1 : Fin 4).succAbove 2 = 3 from rfl,
    show (2 : Fin 4).succAbove 0 = 0 from rfl, show (2 : Fin 4).succAbove 1 = 1 from rfl,
    show (2 : Fin 4).succAbove 2 = 3 from rfl, show (3 : Fin 4).succAbove 0 = 0 from rfl,
    show (3 : Fin 4).succAbove 1 = 1 from rfl, show (3 : Fin 4).succAbove 2 = 2 from rfl,
    show (0 : Fin 3).succ = 1 from rfl, show (1 : Fin 3).succ = 2 from rfl,
    show (2 : Fin 3).succ = 3 from rfl, show (0 : Fin 4).val = 0 from rfl,
    show (1 : Fin 4).val = 1 from rfl, show (2 : Fin 4).val = 2 from rfl,
    show (3 : Fin 4).val = 3 from rfl]
  ring

theorem expansion (p q r s : Point) :
    (Matrix.of ![row p,row q,row r,row s]).det = (det4 p q r s : ℝ) := by
  rcases p with ⟨a,b,c,d⟩
  rcases q with ⟨e,f,g,h⟩
  rcases r with ⟨i,j,k,l⟩
  rcases s with ⟨m,n,o,p⟩
  rw [abstract_det]
  simp only [det4, minor, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
  rfl

theorem det_eq (t : Tet) : (mat t).det =
    (det4 (pt t.1) (pt t.2.1) (pt t.2.2.1) (pt t.2.2.2) : ℝ) := by
  rw [← expansion]
  congr 1
  ext i j
  fin_cases i <;> rfl

theorem independent {t : Tet} (ht : t ∈ cells) : AffineIndependent ℝ (pos ∘ ids t) := by
  have nz : (mat t).det ≠ 0 := by
    rw [det_eq, Int.cast_ne_zero]
    rcases t with ⟨a,b,c,d⟩
    exact Int.natAbs_ne_zero.mp (volumes.2 _ ht)
  exact LinearIndependent.affineIndependent ℝ (Matrix.linearIndependent_rows_of_det_ne_zero nz)

#print axioms independent
end
end Geo
