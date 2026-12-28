import FourTransform
import TetraFinish

noncomputable section
namespace Four

/-- Sufficient conditions for full interlacing of the five monomial images.
There is no hypothesis on the order of the finite minor. -/
theorem sufficient (s B d c : ℤ) (h : General.allowed s B d c) :
    Spline.TN (Spline.Lace (columns s B d c)) := by
  rw [columns_eq]
  exact General.sufficient s B d c h

/-- The inequalities written out for the original subdivision parameters. -/
theorem criterion (s B d c : ℤ) (hs : 0 ≤ s) (hb : 0 ≤ B) (hd : 0 ≤ d)
    (hf : 0 < 2 + 12*s + 8*B + 2*d + c) :
    Spline.TN (Spline.Lace (columns s B d c)) ↔
      1 ≤ s ∧ 1 ≤ B ∧ 1 ≤ d ∧
      (6*s-2)*(d-1) ≤ (B+1)*(c-2*(d-1)) ∧
      (s+B)*(c-2*(d-1)) ≤ (d-1)*(3*s^2+(2*s-2)*B+1) := by
  rw [columns_eq, General.characterization s B d c hs hb hd hf]
  simp only [General.allowed, General.low, General.high, sub_nonneg]

/-- All ordered minors of the doubly infinite matrix are nonnegative exactly
when the eight specified minors of that same matrix are nonnegative. -/
theorem finite_test (s B d c : ℤ) (hs : 0 ≤ s) (hb : 0 ≤ B) (hd : 0 ≤ d)
    (hf : 0 < 2 + 12*s + 8*B + 2*d + c) :
    Spline.TN (Spline.Lace (columns s B d c)) ↔ tested (Spline.Lace (columns s B d c)) := by
  rw [tested_eq, columns_eq]
  exact General.finite_test s B d c hs hb hd hf

/-- With the strict lower bound on the triangle parameter and positive edge
and tetrahedron parameters, two order-four tests suffice. -/
theorem two_tests (s B d c : ℤ) (hs : 1 ≤ s) (hb : 1 < B) (hd : 1 ≤ d)
    (hf : 0 < General.total s B d c) :
    Spline.TN (Spline.Lace (columns s B d c)) ↔
      0 ≤ ((Spline.Lace (columns s B d c)).submatrix ![3,4,5,6] ![1,2,3,4]).det ∧
      0 ≤ ((Spline.Lace (columns s B d c)).submatrix ![-1,0,1,2] ![0,1,2,3]).det := by
  constructor
  · intro h
    exact ⟨h _ _ _ (by decide) (by decide), h _ _ _ (by decide) (by decide)⟩
  · rw [columns_eq]
    intro h
    change 0 ≤ (General.sub s B d c ![3,4,5,6] ![1,2,3,4]).det ∧
      0 ≤ (General.sub s B d c ![-1,0,1,2] ![0,1,2,3]).det at h
    rw [General.cross_det, General.high_det] at h
    exact General.sufficient s B d c ⟨hs,hb.le,hd,
      nonneg_of_mul_nonneg_right h.1 (mul_pos hf (sub_pos.mpr hb)),
      nonneg_of_mul_nonneg_right h.2 hf⟩

/-- Regression cases cover the singular join, the interior of the bounds,
and failure with a zero cross determinant. -/
theorem singular_join : Spline.TN (Spline.Lace (columns 1 1 1 0)) :=
  sufficient _ _ _ _ (by unfold General.allowed; decide)

theorem interior : Spline.TN (Spline.Lace (columns 2 3 3 10)) :=
  sufficient _ _ _ _ (by unfold General.allowed; decide)

theorem zero_cross_insufficient :
    ((Spline.Lace (columns 1 1 2 2)).submatrix ![3,4,5,6] ![1,2,3,4]).det = 0 ∧
    ¬ Spline.TN (Spline.Lace (columns 1 1 2 2)) := by
  constructor
  · rw [columns_eq]
    change (General.sub 1 1 2 2 ![3,4,5,6] ![1,2,3,4]).det = 0
    rw [General.cross_det]
    norm_num
  · rw [criterion 1 1 2 2 (by decide) (by decide) (by decide) (by decide)]
    decide

theorem negative_example : ¬ Spline.TN (Spline.Lace (columns 2 3 2 4)) := by
  rw [criterion 2 3 2 4 (by decide) (by decide) (by decide) (by decide)]
  decide

#print axioms sufficient
#print axioms criterion
#print axioms finite_test
#print axioms two_tests
#print axioms singular_join
#print axioms interior
#print axioms zero_cross_insufficient
#print axioms negative_example
end Four
