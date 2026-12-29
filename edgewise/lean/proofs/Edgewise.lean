import EdgeBridge
import EdgeInput

/-! Athanasiadis–Wagner, Question 6.2, at the level of subdivision polynomials. -/
noncomputable section
namespace Edge
open Polynomial RealRooted Spline Finset

/-- Equation (9) of Athanasiadis, with M the number of vertices of the original
simplex. Use one less for its boundary. -/
def edgewise (r M : ℕ) (p : ℝ[X]) := sect r 0 (colors ℝ r M * p)

theorem edgewise_coeff {r : ℕ} (hr : 0 < r) (M : ℕ) (p : ℝ[X]) (k : ℕ) :
    (edgewise r M p).coeff k =
      (((∑ d ∈ range r, (X : ℝ[X])^d)^M) * p).coeff (r*k) := by
  simp only [edgewise,colors,coeff_sect hr,add_zero]

theorem edgewise_eq (r M : ℕ) (p : ℝ[X]) : edgewise r M p = T r M 0 p := by
  simp only [edgewise,T,pow_zero,one_mul]

variable {n r : ℕ} {h b : ℕ → ℝ[X]} {A : ℕ → ℕ → ℝ[X]}

/-- The two root comparisons hold at every level, including the top one.
The second polynomial of the second comparison is always nonzero. -/
theorem both_comparisons (hr : 2 ≤ r) (a : FaceData n h b A) (s : Strong n h b)
    (m : ℕ) (lo : 2 ≤ m) (hi : m ≤ n) :
    let prev := edgewise r (m-1) (h (m-1))
    let whole := edgewise r m (h m)
    let delta := whole - edgewise r (m-1) (b m)
    StrictInterl prev whole ∧ StrictInterl prev delta ∧
      HasNonnegCoeffs delta ∧ delta.natDegree = m-1 := by
  cases m with
  | zero => omega
  | succ m =>
    simp only [edgewise_eq, Nat.add_sub_cancel]
    exact preserve_level hr (by omega) (a.nn s (by omega) (by omega))
      (a.constant _ (by omega) (by omega)) (a.nn s (by omega) hi)
      (a.constant _ (by omega) hi) (a.degree s (by omega) hi)
      (a.sphere _ lo hi).1.le (a.consecutive s (by omega) hi) (s.theta lo hi).1

/-- Strong interlacing is preserved for every integer r ≥ 2. -/
theorem question62 (hr : 2 ≤ r) (a : FaceData n h b A) (s : Strong n h b) :
    Strong n (fun m => edgewise r m (h m)) (fun m => edgewise r (m-1) (b m)) := by
  constructor
  · intro m lo hi
    exact (both_comparisons hr a s m lo hi.le).1.2.1.2
  · intro m lo hi
    obtain ⟨_,hroot,hpos,hdeg⟩ := both_comparisons hr a s m lo hi
    exact Or.inr ⟨hdeg,hpos,hroot⟩

/-- Interface to geometrically defined output polynomials. The two coefficient
identities are needed only in the relevant dimension ranges. -/
theorem from_subdivision_formulas (hr : 2 ≤ r) (a : FaceData n h b A)
    (s : Strong n h b) (h' b' : ℕ → ℝ[X])
    (whole : ∀ m, 1 ≤ m → m ≤ n → ∀ k, (h' m).coeff k =
      (((∑ d ∈ range r, (X : ℝ[X])^d)^m) * h m).coeff (r*k))
    (boundary : ∀ m, 2 ≤ m → m ≤ n → ∀ k, (b' m).coeff k =
      (((∑ d ∈ range r, (X : ℝ[X])^d)^(m-1)) * b m).coeff (r*k)) :
    Strong n h' b' := by
  have hr' : 0 < r := by omega
  have he (m) (lo : 1 ≤ m) (hi : m ≤ n) : h' m = edgewise r m (h m) := by
    ext k
    rw [whole m lo hi, edgewise_coeff hr']
  have be (m) (lo : 2 ≤ m) (hi : m ≤ n) : b' m = edgewise r (m-1) (b m) := by
    ext k
    rw [boundary m lo hi, edgewise_coeff hr']
  have final := question62 hr a s
  constructor
  · intro m lo hi
    rw [he _ (by omega) hi.le]
    exact final.1 m lo hi
  · intro m lo hi
    rw [he m (by omega) hi,be m lo hi,he (m-1) (by omega) (by omega)]
    exact final.2 m lo hi

#print axioms both_comparisons
#print axioms question62
#print axioms from_subdivision_formulas
end Edge
