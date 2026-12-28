import FourCriterion
import CombineFinish

namespace Four
open Polynomial Combine

/-- Every ordered minor is nonnegative for any carrier counts giving these
face numbers. This uses the Lace definition of the geometric counterexample. -/
theorem from_carriers (s B d c : ℤ) (A : Counts) (ht : Tri A 4)
    (hf : Totals A (Four.faces s B d c) 4)
    (hs : 1 ≤ s) (hb : 1 ≤ B) (hd : 1 ≤ d)
    (lo : (6*s-2)*(d-1) ≤ (B+1)*(c-2*(d-1)))
    (hi : (s+B)*(c-2*(d-1)) ≤ (d-1)*(3*s^2+(2*s-2)*B+1))
    (n : ℕ) (r k : Fin n → ℤ) (hr : StrictMono r) (hk : StrictMono k) :
    0 ≤ ((LaceMinor.lace (fun j : Fin 5 => transform A 4 (X^j.val))).submatrix r k).det := by
  have h : General.allowed s B d c :=
    ⟨hs,hb,hd,sub_nonneg.mpr lo,sub_nonneg.mpr hi⟩
  have he : (fun j : Fin 5 => transform A 4 (X^j.val)) =
      fun j : Fin 5 => row A 4 j.val := by
    funext j
    exact on_X A (show j.val ≤ 4 by omega)
  rw [he]
  change 0 ≤ ((Spline.Lace (fun j : Fin 5 => row A 4 j.val)).submatrix r k).det
  rw [Four.lace_eq ht hf]
  exact General.sufficient _ _ _ _ h n r k hr hk

theorem singular_all (s B : ℤ) (hs : 1 ≤ s) (hb : 1 ≤ B) :
    Spline.TN (Spline.Lace (Four.columns s B 1 0)) :=
  Four.sufficient s B 1 0 (by simp [General.allowed,General.low,General.high,hs,hb])

theorem face_check : Four.faces 2 3 2 4 = LaceMinor.faces := by
  funext m
  match m with
  | 0 | 1 | 2 | 3 | 4 | _+5 => rfl

/-- Specializing the general transform recovers exactly the five polynomials
of the geometric example, before selecting any minor. -/
theorem original_columns : Four.columns 2 3 2 4 = Next.P := by
  funext j
  rw [Four.columns, face_check, on_X _ (show j.val ≤ 4 by omega), ← actual_row]
  unfold row imageH
  apply sumH_congr
  intro i hi
  apply Finset.sum_congr rfl
  intro a ha
  have ha' := Finset.mem_range.mp ha
  rw [canonical_eq (by omega) hi]

#print axioms from_carriers
#print axioms singular_all
#print axioms original_columns
end Four
