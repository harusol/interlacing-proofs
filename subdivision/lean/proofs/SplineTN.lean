import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.Fin.Basic

noncomputable section
namespace Spline
open Matrix

variable {R : Type*} [CommRing R] [LinearOrder R]
variable {I J K L : Type*} [LinearOrder I] [LinearOrder J] [LinearOrder K] [LinearOrder L]

def TN (A : Matrix I J R) : Prop :=
  ∀ (n : ℕ) (r : Fin n → I) (c : Fin n → J), StrictMono r → StrictMono c →
    0 ≤ (A.submatrix r c).det

theorem TN.select {A : Matrix I J R} (h : TN A) {f : K → I} {g : L → J}
    (hf : StrictMono f) (hg : StrictMono g) : TN (A.submatrix f g) := by
  intro n r c hr hc
  exact h n (f ∘ r) (g ∘ c) (hf.comp hr) (hg.comp hc)

theorem TN.reverse {A : Matrix I J R} (h : TN A) {f : K → I} {g : L → J}
    (hf : StrictAnti f) (hg : StrictAnti g) : TN (A.submatrix f g) := by
  intro n r c hr hc
  rw [← Matrix.det_submatrix_equiv_self Fin.revPerm]
  exact h n (fun i => f (r i.rev)) (fun i => g (c i.rev))
    (fun _ _ hij => hf (hr (Fin.rev_lt_rev.mpr hij)))
    (fun _ _ hij => hg (hc (Fin.rev_lt_rev.mpr hij)))

#print axioms TN.reverse
end Spline
