import FiniteKey.Operators

/-!
The specialization is a nonzero rational polynomial, and the numerator
is a nonzero integer polynomial. Both constant terms are 1. This also
checks that natural degree agrees with the usual degree everywhere.
-/
namespace Staircase
noncomputable section
open Polynomial

variable {n : ℕ} {w : Sym n} {P f : ℝ[X]}

theorem key_zero (a : Word n) : key a 0 = 1 := by
  induction a with
  | nil => simp [key,staircase]
  | cons i a ih =>
    change pi i (key a 0) = 1
    rw [ih]
    symm
    apply pi_unique
    simp [reflect]

theorem Counting.eval_zero (h : Counting w P) : P.eval 0 = 1 := by
  obtain ⟨a,ha⟩ := h.1
  simpa [count,key_zero] using h.2 a ha 0

theorem Counting.ne_zero (h : Counting w P) : P ≠ 0 := by
  intro he
  have h₀ := h.eval_zero
  rw [he,Polynomial.eval_zero] at h₀
  exact zero_ne_one h₀

theorem Counting.degree (h : Counting w P) : P.degree = (inversions w : WithBot ℕ) := by
  rw [degree_eq_natDegree h.ne_zero,degree_eq h]

theorem Counting.rational (h : Counting w P) : ∃ p : ℚ[X], p.map (Rat.castHom ℝ) = P := by
  let a := KeyLab.expression (extend_rank w)
  refine ⟨∑ j ∈ Finset.range (a.length+1),
    C ((KeyLab.J a ((KeyLab.aug n)^j) : ℚ) / (Nat.factorial j : ℚ)) * descPochhammer ℚ j,?_⟩
  rw [(counting_iff _ _).mp h,KeyLab.specPoly,KeyLab.curve,Polynomial.map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Polynomial.map_mul,Polynomial.map_C,descPochhammer_map,
    map_div₀,map_intCast,map_natCast,a]

theorem Numerator.coeff_zero (h : Numerator w f) : f.coeff 0 = 1 := by
  obtain ⟨P,hp,he⟩ := h
  rw [← Polynomial.coeff_coe,PowerSeries.coeff_zero_eq_constantCoeff_apply,he]
  simp [PowerSeries.constantCoeff_mk,hp.eval_zero]

theorem Numerator.ne_zero (h : Numerator w f) : f ≠ 0 := by
  intro he
  have h₀ := h.coeff_zero
  rw [he,Polynomial.coeff_zero] at h₀
  exact zero_ne_one h₀

theorem Numerator.degree (h : Numerator w f) : f.degree = (f.natDegree : WithBot ℕ) :=
  degree_eq_natDegree h.ne_zero

theorem Numerator.integral_coeff (h : Numerator w f) (i : ℕ) : ∃ z : ℤ, f.coeff i = (z : ℝ) := by
  obtain ⟨P,hp,he⟩ := h
  obtain ⟨a,ha⟩ := hp.1
  let Q : PowerSeries ℤ :=
    PowerSeries.mk (count a) * (1-PowerSeries.X)^(P.natDegree+1)
  have hQ : PowerSeries.map (Int.castRingHom ℝ) Q = (f : PowerSeries ℝ) := by
    rw [he]
    unfold Q
    rw [map_mul,map_pow,map_sub,map_one,PowerSeries.map_X]
    congr 1
    apply PowerSeries.ext
    intro k
    rw [PowerSeries.coeff_map,PowerSeries.coeff_mk,PowerSeries.coeff_mk,hp.2 a ha]
    rfl
  refine ⟨PowerSeries.coeff i Q,?_⟩
  rw [← Polynomial.coeff_coe,← hQ,PowerSeries.coeff_map]
  rfl

theorem Numerator.integral (h : Numerator w f) : ∃ p : ℤ[X], p.map (Int.castRingHom ℝ) = f := by
  choose a ha using h.integral_coeff
  refine ⟨PowerSeries.trunc (f.natDegree+1) (PowerSeries.mk a),?_⟩
  ext i
  rw [Polynomial.coeff_map,PowerSeries.coeff_trunc]
  split
  · rw [PowerSeries.coeff_mk]
    exact (ha i).symm
  · rename_i hi
    rw [map_zero,coeff_eq_zero_of_natDegree_lt (by omega)]

end
end Staircase
