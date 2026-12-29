import EdgeRows
import RealRooted.ClassicalHurwitzMatrix.Stability.OddEvenConverse
import RealRooted.ClassicalHurwitzMatrix.Stability.Lace
import RealRooted.CommonInterleaver.RootDesc

/-! Reflection supplies the other endpoint of the chain even with common roots. -/
noncomputable section
namespace Edge
open RealRooted Polynomial
variable {n : ℕ} {p t : ℝ[X]} {A : ℕ → ℝ[X]}

theorem reverse_parts (n : ℕ) (p t : ℝ[X]) :
    reflect (2*(n+1)) (oddEvenPolynomial p t) =
      oddEvenPolynomial (reflect n p) (reflect (n+1) t) := by
  ext i
  rw [coeff_reflect]
  obtain ⟨u,rfl|rfl⟩ := Nat.even_or_odd' i
  · rw [coeff_oddEvenPolynomial_even, coeff_reflect]
    by_cases h : u ≤ n+1
    · rw [revAt_le (by omega), revAt_le h, show 2*(n+1)-2*u = 2*(n+1-u) by omega,
        coeff_oddEvenPolynomial_even]
    · rw [revAt_eq_self_of_lt (by omega),revAt_eq_self_of_lt (by omega),
        coeff_oddEvenPolynomial_even]
  · rw [coeff_oddEvenPolynomial_odd, coeff_reflect]
    by_cases h : u ≤ n
    · rw [revAt_le (by omega), revAt_le h,
        show 2*(n+1)-(2*u+1) = 2*(n-u)+1 by omega, coeff_oddEvenPolynomial_odd]
    · rw [revAt_eq_self_of_lt (by omega), revAt_eq_self_of_lt (by omega),
        coeff_oddEvenPolynomial_odd]

theorem reflect_end (hp : HasNonnegCoeffs p) (hd : p.natDegree ≤ n)
    (ht : HasNonnegCoeffs t) (td : t.natDegree ≤ n+1)
    (sym : reflect (n+1) t = t) (h : StrictInterl p t) :
    StrictInterl (reflect n p) t := by
  have stable := (isHurwitzStable_oddEvenPolynomial_iff h.1.1 h.2.1.1).mpr ⟨hp,ht,h⟩
  have bnd : (oddEvenPolynomial p t).natDegree ≤ 2*(n+1) := by
    rw [natDegree_oddEvenPolynomial h.1.1]
    omega
  have hr := stable.reflect bnd
  rw [reverse_parts,sym] at hr
  exact strictInterl_of_isHurwitzStable_oddEvenPolynomial
    (mt reflect_eq_zero_iff.mp h.1.1) h.2.1.1 hr

theorem extend (a : Ordered n A) (hd : (A 0).natDegree ≤ n)
    (last : A n = reflect n (A 0)) (td : t.natDegree ≤ n+1)
    (sym : reflect (n+1) t = t) (h : Above (A 0) t) :
    ∀ i ≤ n, Above (A i) t := by
  intro i hi
  refine ⟨h.1,?_⟩
  rcases h.2 with hz|ht
  · exact Or.inl hz
  have endpt : StrictInterl (A n) t := by
    rw [last]
    exact reflect_end (a.nn 0 (by omega)) hd h.1 td sym ht
  let F (j : ℕ) := if j ≤ n then A j else t
  have chain (j : ℕ) (_ : 0 ≤ j) (le : j < n+1) : StrictInterl (F j) (F (j+1)) := by
    unfold F
    rw [ite_eq_left (by omega)]
    split
    · exact a.pair _ _ (by omega) (by omega)
    · rw [show j = n by omega]; exact endpt
  have pair : StrictInterl (F 0) (F (n+1)) := by simpa [F] using ht
  have he := strictInterl_chain_of_consecutive_of_endpoint F 0 (n+1)
    chain pair i (n+1) (by omega) (by omega) le_rfl
  exact Or.inr (by simpa [F,hi] using he)

#print axioms extend
end Edge
