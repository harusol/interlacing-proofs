import EdgeHurwitz
import EdgeSum
import RealRooted.ClassicalHurwitzMatrix.Stability.OddEvenConverse
import RealRooted.ClassicalHurwitzMatrix.Stability.WeakConverse

/-! Transfer from weak root interlacing to matrices and back. RealRooted.StrictInterl
excludes the zero polynomial but allows shared and repeated roots. -/
noncomputable section
namespace Edge
open Polynomial RealRooted Spline Finset
variable {p q b : ℝ[X]} {r s d : ℕ}

theorem to_matrix (hp : HasNonnegCoeffs p) (hq : HasNonnegCoeffs q)
    (h : StrictInterl p q) : TN (H p q) := by
  rw [H_equiv, ← isHurwitzStable_iff_hurwitz_isTotallyNonneg
    (oddEvenPolynomial_ne_zero_iff.mpr (Or.inl h.1.1))]
  exact (isHurwitzStable_oddEvenPolynomial_iff h.1.1 h.2.1.1).mpr ⟨hp,hq,h⟩

theorem from_matrix (hp : p ≠ 0) (hq : q ≠ 0) (h : TN (H p q)) :
    StrictInterl p q := by
  apply strictInterl_of_isHurwitzStable_oddEvenPolynomial hp hq
  apply isHurwitzStable_of_hurwitz_isTotallyNonneg (oddEvenPolynomial_ne_zero_iff.mpr (Or.inl hp))
  exact (H_equiv _ _).mp h

theorem shifted (hd : d < r) (s : ℕ) (hp : HasNonnegCoeffs p)
    (hc : p.coeff 0 = 1) (a : Above p q) : Above (T r s 0 p) (T r s d q) := by
  have hr : 0 < r := by omega
  refine ⟨T_nn hr s d a.1, ?_⟩
  by_cases hv : T r s d q = 0
  · exact Or.inl hv
  have hq : q ≠ 0 := by
    rintro rfl
    apply hv
    ext k
    simp [T,coeff_sect hr]
  have hn : T r s 0 p ≠ 0 := by
    intro e
    have he := T_const hr s p
    rw [e,coeff_zero,hc] at he
    exact zero_ne_one he
  exact Or.inr (from_matrix hn hv (shifted_tn s hd
    (to_matrix hp a.1 (a.2.resolve_left hq))))

theorem preserve_level (hr : 2 ≤ r) (hs : 0 < s)
    (hp : HasNonnegCoeffs p) (hc : p.coeff 0 = 1) (hq : HasNonnegCoeffs q)
    (hcq : q.coeff 0 = 1) (hd : q.natDegree = s) (hb : b.natDegree ≤ s)
    (pair : StrictInterl p q) (diff : Above p (q-b)) :
    StrictInterl (T r s 0 p) (T r (s+1) 0 q) ∧
    StrictInterl (T r s 0 p) (T r (s+1) 0 q - T r s 0 b) ∧
    HasNonnegCoeffs (T r (s+1) 0 q - T r s 0 b) ∧
    (T r (s+1) 0 q - T r s 0 b).natDegree = s := by
  have hr' : 0 < r := by omega
  have each (i) (hi : i < r) :=
    shifted hi s hp hc (q := q) ⟨hq,Or.inr pair⟩
  have whole : Above (T r s 0 p) (T r (s+1) 0 q) := by
    rw [T_expand hr']
    exact Above.sum (fun i hi => each i (mem_range.mp hi))
  have theta : Above (T r s 0 p) (T r (s+1) 0 q - T r s 0 b) := by
    rw [T_difference hr']
    exact (shifted hr' s hp hc diff).add
      (Above.sum (fun i hi => each i (mem_Ico.mp hi).2))
  have ne : T r (s+1) 0 q ≠ 0 := by
    intro e
    have h := T_const hr' (s+1) q
    rw [e,coeff_zero,hcq] at h
    exact zero_ne_one h
  have deg := difference_degree hr hs hq hd diff.1 hb
  have nd : T r (s+1) 0 q - T r s 0 b ≠ 0 := by
    intro e
    rw [e,natDegree_zero] at deg
    omega
  exact ⟨whole.2.resolve_left ne,theta.2.resolve_left nd,theta.1,deg⟩

#print axioms preserve_level
end Edge
