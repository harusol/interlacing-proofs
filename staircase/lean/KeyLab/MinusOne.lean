import KeyLab.Degree
import Mathlib.Algebra.Ring.GeomSum

/-!
The common root at −1 of the nonconstant specializations.
A truncated geometric sum models the reciprocal of the staircase monomial.
Only polynomial identities in ℤ[x] are needed.
-/
namespace KeyLab
noncomputable section
open MvPolynomial Finset

lemma σσ (i : ℕ) (f : Poly) : σ i (σ i f) = f := by
  rw [rename_rename, show s i ∘ s i = id by funext x; exact Equiv.swap_apply_self ..,
    rename_id_apply]

lemma pair_decomp {n i : ℕ} (hi : i+1 < n) (f : ℕ → Poly) :
    (∏ j ∈ range n, f j) =
      (∏ j ∈ ((range n).erase i).erase (i+1), f j) * (f i * f (i+1)) := by
  have h : i+1 ∈ (range n).erase i :=
    mem_erase.mpr ⟨by omega, mem_range.mpr hi⟩
  rw [← mul_prod_erase _ f (mem_range.mpr (by omega : i < n)), ← mul_prod_erase _ f h]
  ring

lemma pair_invariant {n i : ℕ} {f : ℕ → Poly}
    (h : ∀ j, j ≠ i → j ≠ i+1 → σ i (f j) = f j) :
    σ i (∏ j ∈ ((range n).erase i).erase (i+1), f j) =
      ∏ j ∈ ((range n).erase i).erase (i+1), f j := by
  rw [map_prod]
  refine prod_congr rfl fun j hj => ?_
  obtain ⟨hj', hj⟩ := mem_erase.mp hj
  exact h j (mem_erase.mp hj).1 hj'

lemma D_zero (i : ℕ) : D i 0 = 0 := by
  apply D_unique
  simp

lemma D_mirror_seed {n i : ℕ} (hi : i+1 < n) : D i (σ i (seed n 1)) = 0 := by
  apply D_unique
  rw [σσ, mul_zero, eq_comm, sub_eq_zero]
  let f : ℕ → Poly := fun j => X j ^ (1*(n-1-j))
  have hs : ∀ j, j ≠ i → j ≠ i+1 → σ i (f j) = f j := by
    intro j h h'
    dsimp only [f]
    rw [map_pow, rename_X, s_out h h']
  have he : seed n 1 = ∏ j ∈ range n, f j := rfl
  rw [he, pair_decomp hi f, map_mul, pair_invariant hs]
  dsimp only [f]
  rw [map_mul, map_pow, map_pow, rename_X, rename_X, s_left, s_right,
    one_mul, one_mul, show n-1-i = (n-1-(i+1))+1 by omega, pow_succ, pow_succ]
  ring

def inverseApprox (S : Poly) (r : ℕ) := ∑ j ∈ range r, (1-S)^j

theorem inverseApprox_spec (S : Poly) (r : ℕ) :
    1-S * inverseApprox S r = (1-S)^r := by
  have h := mul_neg_geom_sum (1-S) r
  rw [sub_sub_cancel] at h
  rw [inverseApprox, h, sub_sub_cancel]

theorem inverseApprox_van {S : Poly} (h : atOne S = 1) (r : ℕ) :
    Van r (1-S * inverseApprox S r) := by
  rw [inverseApprox_spec]
  exact Van.pow (by rw [map_sub, map_one, h, sub_self]) _

theorem inverseApprox_unique {a : Word} {S G : Poly} (h : atOne S = 1)
    (hG : Van (a.length+1) (1-S*G)) :
    J a (inverseApprox S (a.length+1)) = J a G := by
  let F := inverseApprox S (a.length+1)
  have hF := inverseApprox_van h (a.length+1)
  have h₁ := (hG.mul_left F).J_zero (Nat.lt_succ_self a.length)
  have h₂ := (hF.mul_left G).J_zero (Nat.lt_succ_self a.length)
  change J a F = J a G
  rw [← sub_eq_zero, ← J_sub, show F-G = F*(1-S*G) - G*(1-S*F) by ring,
    J_sub, h₁, h₂, sub_zero]

lemma act_zero (a : Word) : act a 0 = 0 := by
  induction a <;> simp [act, D_zero, *]

lemma J_inverseApprox_zero {n i : ℕ} (hi : i+1 < n) (b : Word) :
    J (b++[i]) (inverseApprox (seed n 1) ((b++[i]).length+1)) = 0 := by
  let S := seed n 1
  let T := S * σ i S
  let r := (b++[i]).length+1
  have ht : σ i T = T := by rw [show T = S * σ i S from rfl, map_mul, σσ, mul_comm]
  have hg : σ i (inverseApprox T r) = inverseApprox T r := by
    simp only [inverseApprox, map_sum, map_pow, map_sub, map_one, ht]
  have hT : atOne T = 1 := by
    rw [show T = S * σ i S from rfl, map_mul, atOne_rename]
    simp [S]
  have hv : Van r (1-S*(inverseApprox T r * σ i S)) := by
    rw [mul_comm (inverseApprox T r), ← mul_assoc]
    exact inverseApprox_van hT r
  rw [inverseApprox_unique (atOne_seed _ _) hv, J_append, act, act, D_mul hg]
  change J b (inverseApprox T r * D i (σ i (seed n 1))) = _
  rw [D_mirror_seed hi, mul_zero, J, act_zero, map_zero]

theorem J_sum (a : Word) (s : Finset ℕ) (f : ℕ → Poly) :
    J a (∑ j ∈ s, f j) = ∑ j ∈ s, J a (f j) := by
  induction s using Finset.induction_on with
  | empty => simp [J, act_zero]
  | insert i s hi ih => rw [sum_insert hi, sum_insert hi, J_add, ih]

lemma eval_desc_neg_one (j : ℕ) :
    (descPochhammer ℝ j).eval (-1) = (-1 : ℝ)^j * (Nat.factorial j : ℝ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [descPochhammer_succ_eval, ih, Nat.factorial_succ, pow_succ]
    push_cast
    ring

theorem curve_neg_one (n : ℕ) (a : Word) :
    (curve n a).eval (-1) = (J a (inverseApprox (seed n 1) (a.length+1)) : ℝ) := by
  rw [curve, Polynomial.eval_finset_sum, inverseApprox, J_sum, Int.cast_sum]
  refine sum_congr rfl fun j _ => ?_
  have hh : (1-seed n 1)^j = C ((-1 : ℤ)^j) * (aug n)^j := by
    rw [map_pow, ← mul_pow, map_neg, map_one, neg_one_mul, aug, neg_sub]
  rw [Polynomial.eval_mul, Polynomial.eval_C, eval_desc_neg_one, hh, J_C_mul]
  have hn : (Nat.factorial j : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  push_cast
  field_simp

theorem curve_neg_one_zero {n : ℕ} {a : Word} (ha : Valid n a) (hne : a ≠ []) :
    (curve n a).eval (-1) = 0 := by
  induction a using List.reverseRecOn with
  | nil => contradiction
  | append_singleton b i _ =>
    have hi := ha i (by simp)
    rw [curve_neg_one, J_inverseApprox_zero hi, Int.cast_zero]

theorem specPoly_neg_one {n : ℕ} {w : Perm} (hw : InRank n w)
    (hne : 0 < invCount n w) : (specPoly hw).eval (-1) = 0 := by
  apply curve_neg_one_zero (expression_valid hw)
  intro h
  rw [← expression_length hw, h, List.length_nil] at hne
  omega

end
end KeyLab
