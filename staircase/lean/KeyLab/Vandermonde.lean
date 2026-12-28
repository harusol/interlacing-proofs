import KeyLab.MinusOne

/-!
An unnormalised Weyl functional, defined by its integer values on monomials.
It is self-adjoint for the isobaric operators. The proof uses only adjacent
swaps in a product, with no determinant or specialization limit.
-/
namespace KeyLab
noncomputable section
open Finset MvPolynomial

/-- Vandermonde product on positions t,...,t+n-1, with earlier minus later. -/
def vand : ℕ → ℕ → (ℕ → ℤ) → ℤ
  | 0, _, _ => 1
  | n+1, t, x => (∏ j ∈ range n, (x t - x (t+1+j))) * vand n (t+1) x

lemma vand_congr {n t : ℕ} {x y : ℕ → ℤ} (h : ∀ i, t ≤ i → i < t+n → x i = y i) :
    vand n t x = vand n t y := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    rw [vand, vand, ih (t := t+1) (fun i h₁ h₂ => h i (by omega) (by omega))]
    congr 1
    refine prod_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    rw [h t (by omega) (by omega), h (t+1+j) (by omega) (by omega)]

lemma vand_swap_first (n t : ℕ) (x : ℕ → ℤ) :
    vand (n+2) t (x ∘ s t) = - vand (n+2) t x := by
  have h : vand n (t+2) (x ∘ s t) = vand n (t+2) x := by
    apply vand_congr
    intro i hi _
    rw [Function.comp_apply, s_out (by omega) (by omega)]
  have ho (j : ℕ) : s t (t+1+1+j) = t+1+1+j := s_out (by omega) (by omega)
  rw [vand, vand, vand, vand, h, prod_range_succ', prod_range_succ' _ n]
  have ho' (j : ℕ) : s t (t+1+(j+1)) = t+1+(j+1) := s_out (by omega) (by omega)
  simp only [Function.comp_apply, s_left, s_right, Nat.add_zero, ho, ho']
  ring_nf

lemma vand_swap {i n t : ℕ} (ht : t ≤ i) (hi : i+1 < t+n) (x : ℕ → ℤ) :
    vand n t (x ∘ s i) = - vand n t x := by
  induction n generalizing t with
  | zero => omega
  | succ n ih =>
    by_cases h : i = t
    · subst i
      cases n with
      | zero => omega
      | succ n => exact vand_swap_first n t x
    have ht' : t+1 ≤ i := by omega
    have hh : (∏ j ∈ range n, ((x ∘ s i) t - (x ∘ s i) (t+1+j))) =
        ∏ j ∈ range n, (x t - x (t+1+j)) := by
      let k := i-(t+1)
      have hk : k+1 < n := by unfold k; omega
      refine prod_equiv (s k) ?_ ?_
      · intro j
        simp only [s, Equiv.swap_apply_def, mem_range]
        split_ifs <;> omega
      intro j _
      have hs : s i (t+1+j) = t+1+s k j := by
        have hh := congrFun (s_shift (t+1) k) j
        rw [show t+1+k = i by unfold k; omega] at hh
        exact hh
      rw [Function.comp_apply, Function.comp_apply, hs, s_out (by omega) (by omega)]
    rw [vand, vand, hh, ih ht' (by omega), mul_neg]

abbrev Index := ℕ →₀ ℕ

/-- On a monomial of exponent e this is the product of
eᵢ−eⱼ+j−i over t ≤ i < j < t+n. -/
def W (n t : ℕ) : Poly →+ ℤ :=
  Finsupp.liftAddHom (fun e : Index =>
    AddMonoidHom.mulRight (vand n t (fun i => (e i : ℤ) - i)))

theorem W_monomial (n t : ℕ) (e : Index) (c : ℤ) :
    W n t (monomial e c) = c * vand n t (fun i => (e i : ℤ) - i) := by
  exact Finsupp.liftAddHom_apply_single
    (fun d : Index => AddMonoidHom.mulRight (vand n t (fun i => (d i : ℤ) - i))) e c

theorem W_C_mul (n t : ℕ) (c : ℤ) (f : Poly) :
    W n t (C c * f) = c * W n t f := by
  induction f using MvPolynomial.induction_on' with
  | monomial e b =>
    rw [C_mul_monomial, W_monomial, W_monomial, mul_assoc]
  | add f g hf hg => rw [mul_add, map_add, map_add, hf, hg, mul_add]

theorem W_zero (t : ℕ) (f : Poly) : W 0 t f = atOne f := by
  induction f using MvPolynomial.induction_on' with
  | monomial e c =>
    rw [W_monomial, vand, eval_monomial]
    simp [Finsupp.prod]
  | add f g hf hg => rw [map_add, map_add, hf, hg]

/-- The extra X_{i+1} exactly compensates the offset −j in the exponent. -/
theorem W_swap {n i : ℕ} (hi : i+1 < n) (f : Poly) :
    W n 0 (X (i+1) * σ i f) = - W n 0 (X (i+1) * f) := by
  induction f using MvPolynomial.induction_on' with
  | add f g hf hg =>
    rw [map_add, mul_add, map_add, mul_add, map_add, hf, hg, neg_add]
  | monomial e c =>
    rw [rename_monomial, X, monomial_mul, monomial_mul, W_monomial, W_monomial]
    let x := fun j : ℕ => (((Finsupp.single (i+1) 1 + e : Index) j : ℕ) : ℤ) - j
    have he : (fun j : ℕ => (((Finsupp.single (i+1) 1 + Finsupp.mapDomain (s i) e : Index) j : ℕ) : ℤ) - j) =
        x ∘ s i := by
      funext j
      simp only [x, Finsupp.add_apply, Finsupp.mapDomain_equiv_apply, Function.comp_apply,
        show (s i).symm = s i from rfl, Finsupp.single_apply]
      by_cases h : j = i ∨ j = i+1
      · rcases h with h | h <;> subst j <;> simp only [s_left, s_right] <;> split_ifs <;> omega
      rw [s_out (by omega) (by omega)]
    rw [he, vand_swap (Nat.zero_le i) (by omega), mul_neg]

lemma ordinary_fixed {i : ℕ} {f h : Poly} (he : f - σ i f = (X i - X (i+1)) * h) :
    σ i h = h := by
  have hm := congrArg (σ i) he
  rw [map_sub, σσ, map_mul, map_sub, rename_X, rename_X, s_left, s_right] at hm
  apply mul_left_cancel₀ (diff_ne i)
  rw [← he, ← neg_sub (X (i+1) : Poly) (X i), neg_mul, ← hm, neg_sub]

theorem W_D {n i : ℕ} (hi : i+1 < n) (f : Poly) : W n 0 (D i f) = W n 0 f := by
  obtain ⟨h, he⟩ := diff_dvd i f
  have hs := ordinary_fixed he
  have hz := W_swap hi h
  rw [hs] at hz
  have hd : D i f = f + X (i+1) * h := by
    apply D_unique
    rw [mul_add, mul_left_comm _ (X (i+1)), ← he]
    ring
  rw [hd, map_add]
  omega

theorem W_adjoint {n i : ℕ} (hi : i+1 < n) (f g : Poly) :
    W n 0 (D i f * g) = W n 0 (f * D i g) := by
  rw [← W_D hi (D i f * g), D_mul (σ_D i f), ← W_D hi (f * D i g),
    mul_comm f (D i g), D_mul (σ_D i g), mul_comm]

theorem W_word {n : ℕ} {a : Word} (ha : Valid n a) (f g : Poly) :
    W n 0 (act a f * g) = W n 0 (f * act a.reverse g) := by
  induction a generalizing g with
  | nil => rfl
  | cons i a ih =>
    rw [act, W_adjoint ha.head, ih ha.tail, List.reverse_cons, act_append, act, act]

end
end KeyLab
