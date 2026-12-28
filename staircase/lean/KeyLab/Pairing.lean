import KeyLab.Vandermonde

/-!
Recover evaluation at one by peeling off the highest forward difference in
one row of the Vandermonde at a time. This is an identity over ℤ[x].
-/
namespace KeyLab
noncomputable section
open Finset MvPolynomial fwdDiff

def normalizer (n : ℕ) : ℤ := ∏ j ∈ range n, (Nat.factorial j : ℤ)

theorem normalizer_pos (n : ℕ) : 0 < normalizer n := by
  exact prod_pos (fun j _ => by exact_mod_cast Nat.factorial_pos j)

lemma W_ignores {n t i : ℕ} (hi : i < t) (r : ℕ) (f : Poly) :
    W n t (X i ^ r * f) = W n t f := by
  induction f using MvPolynomial.induction_on' with
  | add f g hf hg => rw [mul_add, map_add, hf, hg, map_add]
  | monomial e c =>
    rw [X_pow_eq_monomial, monomial_mul, one_mul, W_monomial, W_monomial]
    congr 1
    apply vand_congr
    intro j hj _
    rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (by omega), zero_add]

def row (n t : ℕ) (e : Index) : Polynomial ℤ :=
  ∏ j ∈ range n, (Polynomial.X -
    Polynomial.C ((e (t+1+j) : ℤ) - (t+1+j : ℕ)))

theorem row_monic (n t : ℕ) (e : Index) : (row n t e).Monic :=
  Polynomial.monic_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)

theorem row_degree (n t : ℕ) (e : Index) : (row n t e).natDegree = n := by
  rw [row, Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)]
  simp only [Polynomial.natDegree_X_sub_C, sum_const, card_range, smul_eq_mul, mul_one]

lemma W_row (n t m : ℕ) (e : Index) (c : ℤ) :
    W (n+1) t (X t ^ m * monomial e c) =
      (row n t e).eval ((e t : ℤ) - t + m) * W n (t+1) (monomial e c) := by
  rw [W_ignores (n := n) (Nat.lt_succ_self t) m (monomial e c) |>.symm,
    X_pow_eq_monomial, monomial_mul, W_monomial, W_monomial, vand, row, Polynomial.eval_prod]
  have he (j : ℕ) : (Finsupp.single t m + e : Index) (t+1+j) = e (t+1+j) := by
    rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (by omega), zero_add]
  have ht : (((Finsupp.single t m + e : Index) t : ℕ) : ℤ) - t = (e t : ℤ) - t + m := by
    rw [Finsupp.add_apply, Finsupp.single_eq_same, Nat.cast_add]
    ring
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, ht, he]
  ring

lemma W_row_difference (n t r m : ℕ) (e : Index) (c : ℤ) :
    W (n+1) t ((X t - 1)^r * (X t ^ m * monomial e c)) =
      Δ_[1]^[r] (row n t e).eval ((e t : ℤ) - t + m) * W n (t+1) (monomial e c) := by
  induction r generalizing m with
  | zero =>
    rw [pow_zero, one_mul]
    exact W_row _ _ _ _ _
  | succ r ih =>
    have hm : (X t - 1)^(r+1) * (X t ^ m * monomial e c) =
        (X t - 1)^r * (X t ^ (m+1) * monomial e c) -
        (X t - 1)^r * (X t ^ m * monomial e c) := by
      rw [pow_succ, pow_succ (X t) m]
      ring
    rw [hm, map_sub, ih, ih, Function.iterate_succ_apply', fwdDiff,
      sub_mul, Nat.cast_add, Nat.cast_one, add_assoc]

theorem W_peel (n t : ℕ) (f : Poly) :
    W (n+1) t ((X t - 1)^n * f) = (Nat.factorial n : ℤ) * W n (t+1) f := by
  induction f using MvPolynomial.induction_on' with
  | add f g hf hg => rw [mul_add, map_add, hf, hg, map_add, mul_add]
  | monomial e c =>
    have h := W_row_difference n t n 0 e c
    have hm := (row n t e).fwdDiff_iter_degree_eq_factorial
    rw [row_degree, (row_monic n t e).leadingCoeff, one_smul] at hm
    rw [pow_zero, one_mul, hm] at h
    simpa only [Pi.natCast_def, Pi.ofNat_apply] using h

/-- One factor of (det x)^p times the product of (1−xᵢ⁻¹)^λᵢ.
This expression has no negative exponents, and represents the indicated
Laurent expression whenever λᵢ ≤ p. -/
def cell (p i d : ℕ) : Poly := (X i - 1)^d * X i^(p-d)

def shape (n p : ℕ) (lam : ℕ → ℕ) : Poly := ∏ j ∈ range n, cell p j (lam j)

theorem W_stair_offset (n t p : ℕ) (f : Poly) :
    W n t ((∏ j ∈ range n, cell p (t+j) (n-1-j)) * f) =
    normalizer n * atOne f := by
  induction n generalizing t with
  | zero => simp [normalizer, W_zero]
  | succ n ih =>
    have he : (∏ j ∈ range n, cell p (t+(j+1)) (n+1-1-(j+1))) =
        ∏ j ∈ range n, cell p (t+1+j) (n-1-j) := by
      apply prod_congr rfl
      intro j _
      rw [show t+(j+1) = t+1+j by omega, show n+1-1-(j+1) = n-1-j by omega]
    rw [prod_range_succ', he, Nat.add_zero t, Nat.add_sub_cancel, Nat.sub_zero,
      mul_comm _ (cell p t n), show cell p t n = (X t - 1)^n * X t^(p-n) from rfl,
      mul_assoc, mul_assoc, W_peel,
      W_ignores (Nat.lt_succ_self t), ih]
    unfold normalizer
    rw [prod_range_succ]
    ring

def stairShape (n p : ℕ) : Poly := shape n p (fun i => n-1-i)

theorem W_stair (n p : ℕ) (f : Poly) :
    W n 0 (stairShape n p * f) = normalizer n * atOne f := by
  simpa only [stairShape, shape, Nat.zero_add] using W_stair_offset n 0 p f

/-- Adjoint pairing of the original key with the transformed staircase. -/
theorem pairing {n : ℕ} {a : Word} (ha : Valid n a) (p k : ℕ) :
    normalizer n * P n a k = W n 0 (act a.reverse (stairShape n p) * seed n k) := by
  rw [W_word (valid_reverse ha), List.reverse_reverse, W_stair]
  rfl

end
end KeyLab
