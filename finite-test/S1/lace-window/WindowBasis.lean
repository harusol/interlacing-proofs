import SplineLace
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.Rat.Cast.Order

/-! The subdivision recurrence forces a basis, even after deleting both
endpoints. No positivity of the matrix minors is assumed. -/
noncomputable section
namespace LaceWindow
open Polynomial Spline
variable {n : ℕ} {P : ℕ → ℕ → ℚ[X]}

/-- Polynomial inputs from a feasible f-triangle. Only the first polynomial
in each size needs support and normalization assumptions. -/
structure Data (n : ℕ) (P : ℕ → ℕ → ℚ[X]) : Prop where
  start : P 0 0 = 1
  const : ∀ m, m ≤ n → (P m 0).coeff 0 = 1
  deg : ∀ m, m < n → (P (m+1) 0).natDegree ≤ m
  mass : ∀ m, m ≤ n → (P m 0).eval 1 ≠ 0
  diff : ∀ m, m < n → ∀ j, j ≤ m →
    P (m+1) (j+1) - P (m+1) j = (X-1) * P m j

theorem Data.edges (h : Data n P) (m : ℕ) (hm : m ≤ n) (j : ℕ) (hj : j ≤ m) :
    (P m j).natDegree ≤ m ∧
    (P m j).coeff 0 = (if j = 0 then 1 else 0) ∧
    (P m j).coeff m = (if j = m then 1 else 0) := by
  induction m generalizing j with
  | zero =>
    have : j = 0 := by omega
    simp [this, h.start]
  | succ m prev =>
    have hm' : m < n := hm
    induction j with
    | zero =>
      have hd := h.deg m hm'
      have he : (P (m+1) 0).coeff (m+1) = 0 :=
        coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hd)
      simp [h.const _ hm, he, Nat.le_succ_of_le hd]
    | succ j step =>
      have hj' : j ≤ m := by omega
      obtain ⟨hd, hc, ht⟩ := step (by omega)
      obtain ⟨hd', hc', ht'⟩ := prev (by omega) j hj'
      have he : (P m j).coeff (m+1) = 0 :=
        coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hd')
      rw [sub_eq_iff_eq_add.mp (h.diff m hm' j hj')]
      refine ⟨(natDegree_add_le _ _).trans (max_le ?_ hd), ?_, ?_⟩
      · apply natDegree_mul_le.trans
        have ha : (X-1 : ℚ[X]).natDegree ≤ 1 := by simpa using natDegree_X_sub_C_le (1:ℚ)
        omega
      · simp [sub_mul, hc, hc']
      · simp [sub_mul, coeff_X_mul, he, ht, ht', show j ≠ m+1 by omega]

private theorem eval_functional {m : ℕ} (L : ℚ[X] →ₗ[ℚ] ℚ) (p : ℚ[X])
    (hd : p.natDegree ≤ m) (hz : ∀ i, i ≤ m → L (X^i) = L 1) :
    L p = p.eval 1 * L 1 := by
  have h := Nat.lt_succ_of_le hd
  rw [eval_eq_sum_range' h, Finset.sum_mul]
  conv => lhs; rw [as_sum_range_C_mul_X_pow' p h, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← smul_eq_C_mul, map_smul, hz i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
  simp

theorem Data.basis (h : Data n P) (m : ℕ) (hm : m ≤ n) (L : ℚ[X] →ₗ[ℚ] ℚ)
    (hz : ∀ j, j ≤ m → L (P m j) = 0) (i : ℕ) (hi : i ≤ m) : L (X^i) = 0 := by
  induction m generalizing L i with
  | zero =>
    have : i = 0 := by omega
    simpa [this, h.start] using hz 0 le_rfl
  | succ m prev =>
    let D := L.comp (LinearMap.mulLeft ℚ (X-1 : ℚ[X]))
    have hz' (j) (hj : j ≤ m) : D (P m j) = 0 := by
      change L ((X-1) * P m j) = 0
      rw [← h.diff m hm j hj, map_sub, hz _ (by omega), hz _ (by omega), sub_zero]
    have hc (k : ℕ) (hk : k ≤ m+1) : L (X^k) = L 1 := by
      induction k with
      | zero => simp
      | succ k step =>
        have e := prev (by omega) D hz' k (by omega)
        change L ((X-1) * X^k) = 0 at e
        rw [sub_mul, one_mul, ← pow_succ', map_sub, sub_eq_zero] at e
        exact e.trans (step (by omega))
    have he := eval_functional L (P (m+1) 0) (Nat.le_succ_of_le (h.deg m hm)) hc
    rw [hz _ (by omega)] at he
    exact (hc i hi).trans ((mul_eq_zero.mp he.symm).resolve_left (h.mass _ hm))

theorem Data.interior (h : Data n P) (L : ℚ[X] →ₗ[ℚ] ℚ)
    (hz : ∀ j, 0 < j → j < n → L (P n j) = 0)
    (i : ℕ) (hi : 0 < i) (hi' : i < n) : L (X^i) = 0 := by
  let M := L - L (P n 0) • lcoeff ℚ 0 - L (P n n) • lcoeff ℚ n
  have hh (j) (hj : j ≤ n) : M (P n j) = 0 := by
    obtain ⟨_,hc,ht⟩ := h.edges n le_rfl j hj
    simp only [M, LinearMap.sub_apply, LinearMap.smul_apply, lcoeff_apply,
      smul_eq_mul, hc, ht]
    by_cases h0 : j = 0
    · subst j; simp [show 0 ≠ n by omega]
    by_cases hn : j = n
    · subst j; simp [show n ≠ 0 by omega]
    simp [h0, hn, hz j (by omega) (by omega)]
  have he := h.basis n le_rfl M hh i hi'.le
  simpa [M, coeff_X_pow, show 0 ≠ i by omega, show n ≠ i by omega] using he

def pairing {m : ℕ} (c : Fin m → ℤ) (z : Fin m → ℚ) (u : ℤ) : ℚ[X] →ₗ[ℚ] ℚ where
  toFun p := (fun k => coeffZ p (c k - u)) ⬝ᵥ z
  map_add' p q := by
    simp only [dotProduct, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold coeffZ
    split <;> simp [add_mul]
  map_smul' a p := by
    simp only [dotProduct, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold coeffZ
    split <;> simp [coeff_smul, mul_assoc]

theorem pairing_pow {m : ℕ} {c : Fin m → ℤ} (hc : StrictMono c) (z : Fin m → ℚ)
    (u : ℤ) (k : Fin m) (hk : u ≤ c k) :
    pairing c z u (X^(c k - u).toNat) = z k := by
  change ∑ j, coeffZ (X^(c k-u).toNat) (c j - u) * z j = _
  rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ k)]
  · simp [coeffZ, show ¬ c k - u < 0 by omega]
  intro j _ hj
  have hn := hc.injective.ne hj
  simp only [coeffZ, coeff_X_pow]
  split_ifs <;> first | omega | simp

#print axioms Data.interior
end LaceWindow
