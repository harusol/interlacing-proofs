import WindowSharp
import CombineFinish

/-! Attach the order-four threshold to the geometric realization, using
the actual subdivision map, rather than assuming its coefficient table. -/
noncomputable section
namespace LaceWindow.Tetra
open Polynomial Spline

def inducedRows (j : Fin 5) : ℚ[X] :=
  (Combine.induced 4 (X^j.val)).map (Int.castRingHom ℚ)

theorem induced_eq : inducedRows = rows p 4 := by
  have h : (fun j : Fin 5 => Combine.induced 4 (X^j.val)) = Next.P :=
    Combine.counterexample.2.2.2.2.2.2.1
  rw [Next.P_eq] at h
  funext j
  have hj : Combine.induced 4 (X^j.val) = LaceMinor.rows j := congrFun h j
  rw [inducedRows,hj,LaceMinor.rows_eq]
  fin_cases j <;> norm_num [LaceMinor.pack,LaceMinor.table,rows,p,map_ofNat]

theorem geometric_threshold :
    Next.Realization ∧ Next.Restrictions ∧ Strong.StrongFour Next.H Next.T ∧
      Through 3 (Lace inducedRows) ∧ ¬Through 4 (Lace inducedRows) := by
  rw [induced_eq]
  exact ⟨Next.geometry, Next.restrictions, Next.strict, through_three, fails_four⟩

#print axioms induced_eq
#print axioms geometric_threshold
end LaceWindow.Tetra
