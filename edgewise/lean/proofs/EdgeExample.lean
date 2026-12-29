import Edgewise
import RealRooted.WagnerX.NonnegativeRoots

/-! Two segment inputs. One has zero boundary difference, the other has difference X. -/
noncomputable section
namespace Edge.Example
open Polynomial RealRooted Finset

def h (t : ℝ[X]) (m : ℕ) := if m = 2 then t + (1+X) else 1
def b (m : ℕ) : ℝ[X] := if m = 2 then 1+X else 1
def row (i : ℕ) : ℝ[X] := if i = 0 then 1 else X
def A (t : ℝ[X]) (m : ℕ) := if m = 2 then step 1 row t else row

theorem segment {t : ℝ[X]} (ht : t = 0 ∨ t = X) :
    FaceData 2 (h t) b (A t) ∧ Strong 2 (h t) b := by
  have e : reflect 2 (X : ℝ[X]) = X := by
    have hh := reflect_monomial 2 1 (R := ℝ)
    rw [revAt_le (by decide), pow_one] at hh
    exact hh
  have sym : reflect 2 t = t := by
    rcases ht with rfl|rfl
    · exact reflect_zero
    · exact e
  have diff : h t 2 - b 2 = t := by simp [h,b]
  have sum : (∑ i ∈ range 2, row i) = 1+X := by simp [sum_range_succ,row]
  constructor
  · constructor
    · simp [h]
    · intro m hm hi
      rcases (show m = 1 ∨ m = 2 by omega) with rfl|rfl <;>
        rcases ht with rfl|rfl <;> simp [h]
    · intro m hm hi
      rw [show m = 2 by omega]
      simp [b,add_comm (1 : ℝ[X]) X,coeff_one]
    · intro m hm hi
      rw [show m = 2 by omega,diff,sym]
    · intro m hm hi
      rcases (show m = 1 ∨ m = 2 by omega) with rfl|rfl
      · simp [A,h,row]
      · simp [A,h,step,Nat.Ico_zero_eq_range,sum]
    · intro m hm hi
      rcases (show m = 1 ∨ m = 2 by omega) with rfl|rfl
      · simp [A,h,row,reflect_one]
      · change step 1 row t 2 = reflect 2 (t + (1+X))
        rw [step, show Ico 2 (1+1) = (∅ : Finset ℕ) by decide, sum_empty, sum,
          reflect_add, sym, reflect_add, e, reflect_one]
        ring
    · intro m hm hi i _
      rw [show m = 1 by omega,diff]
      rfl
  · refine ⟨fun m lo hi => False.elim (by omega), ?_⟩
    intro m lo hi
    rw [show m = 2 by omega,diff]
    rcases ht with rfl|rfl
    · exact Or.inl rfl
    refine Or.inr ⟨natDegree_X, hasNonnegCoeffs_X, ?_⟩
    have hh := StrictInterl.refl (f := (1 : ℝ[X])) one_ne_zero (by simp)
    simpa [h] using strictInterl_mul_X_of_strictInterl_of_nonneg hh
      hasNonnegCoeffs_one hasNonnegCoeffs_one

theorem subdivided {r : ℕ} (hr : 2 ≤ r) {t : ℝ[X]} (ht : t = 0 ∨ t = X) :
    Strong 2 (fun m => edgewise r m (h t m)) (fun m => edgewise r (m-1) (b m)) :=
  question62 hr (segment ht).1 (segment ht).2

#print axioms subdivided
end Edge.Example
