import KeyLab.Expansion

/-!
Correctness of every Vandermonde row and its fast path for zero suffixes.
Relate the polynomial weight to the unnormalised integer functional W.
-/
namespace KeyLab.Kernel
noncomputable section
open MvPolynomial Finset

theorem rowEval_eq (m c h n : ℕ) :
    rowEval m c h n = ∏ j ∈ range n, (((c+j*m : ℕ) : ℤ) - digit h j) := by
  induction n generalizing c h with
  | zero => rw [range_zero, prod_empty]; rfl
  | succ n ih =>
    change (if h=0 then forceN c (fun d => (rowZero m d (n+1) : ℤ)) else
      ((c : ℤ) - (h%16 : ℕ)) * rowEval m (c+m) (h/16) n) = _
    by_cases he : h = 0
    · subst h
      rw [if_pos rfl, forceN_eq, rowZero_eq, Nat.cast_prod]
      simp [digit]
    rw [if_neg he, prod_range_succ', ih, Nat.zero_mul, Nat.add_zero, digit_zero, mul_comm]
    congr 1
    refine prod_congr rfl fun j _ => ?_
    rw [digit_succ, show c+(j+1)*m = c+m+j*m by ring]

def val (z : ℤ) (h t i : ℕ) : ℤ := digit h (i-t) - z * i

theorem vandZero_eq (m n t : ℕ) :
    (vandZero m n : ℤ) = vand n t (val m 0 t) := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    have ht : val (m : ℤ) 0 t = val (m : ℤ) 0 (t+1) := by
      funext i
      simp [val, digit]
    change ((rowZero m m n * vandZero m n : ℕ) : ℤ) = _
    rw [Nat.cast_mul, ih (t+1), ← ht, vand, rowZero_eq, Nat.cast_prod]
    congr 1
    refine prod_congr rfl fun j _ => ?_
    simp [val, digit]
    ring

theorem vandEval_offset (m h n t : ℕ) :
    vandEval n m h = vand n t (val m h t) := by
  induction n generalizing h t with
  | zero => rfl
  | succ n ih =>
    change (if h=0 then (vandZero m (n+1) : ℤ) else
      rowEval m (m+h%16) (h/16) n * vandEval n m (h/16)) = _
    by_cases he : h=0
    · subst h
      rw [if_pos rfl, vandZero_eq m _ t]
    have ht : vand n (t+1) (val m h t) = vand n (t+1) (val m (h/16) (t+1)) := by
      apply vand_congr
      intro i hi _
      rw [val, val, show i-t = i-(t+1)+1 by omega, digit_succ]
    rw [if_neg he, vand, ht, ih (h/16) (t+1), rowEval_eq]
    congr 1
    refine prod_congr rfl fun j _ => ?_
    rw [val, val, Nat.sub_self, digit_zero, show t+1+j-t = j+1 by omega, digit_succ]
    push_cast
    ring

def numPairs (n : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun i r => i+r) n

lemma vand_reflect (n t : ℕ) (c : ℤ) (x : ℕ → ℤ) :
    vand n t (fun j => c - x j) = (-1 : ℤ)^(numPairs n) * vand n t x := by
  induction n generalizing t with
  | zero => simp [vand, numPairs]
  | succ n ih =>
    have he : (∏ j ∈ range n, (c - x t - (c - x (t+1+j)))) =
        (-1 : ℤ)^n * ∏ j ∈ range n, (x t - x (t+1+j)) := by
      rw [← show (∏ _j ∈ range n, (-1 : ℤ)) = (-1 : ℤ)^n by simp, ← prod_mul_distrib]
      exact prod_congr rfl fun _ _ => by ring
    rw [vand, vand, ih, he, show numPairs (n+1) = n+numPairs n from rfl, pow_add]
    ring

lemma W_product (n : ℕ) (e : ℕ → ℕ) :
    W n 0 (∏ j ∈ range n, X j ^ e j) = vand n 0 (fun i => (e i : ℤ)-i) := by
  simp only [X_pow_eq_monomial, ← monomial_sum_one, W_monomial, one_mul]
  apply vand_congr
  intro i _ hi
  rw [Nat.zero_add] at hi
  rw [Finsupp.finset_sum_apply, sum_eq_single_of_mem i (mem_range.mpr hi),
    Finsupp.single_eq_same]
  exact fun j _ hj => Finsupp.single_eq_of_ne hj.symm

/-- Evaluate the reflected argument z=−k−1. The factor (-1)^N is the
sign change in each of the N pairs. -/
theorem weight_at_nat {p : ℕ} (hp : 15 ≤ p) (n k h : ℕ) :
    vand n 0 (val (-(k : ℤ)-1) h 0) =
      (-1 : ℤ)^(numPairs n) * W n 0 (atom n p h * seed n k) := by
  rw [atom, seed, ← prod_mul_distrib]
  simp only [← pow_add]
  rw [W_product, ← vand_reflect n 0 ((p : ℤ) + k*(n-1 : ℕ))]
  apply vand_congr
  intro j _ hj
  have hb := digit_lt h j
  rw [Nat.zero_add] at hj
  rw [val, Nat.sub_zero, Nat.cast_add, Nat.cast_sub (by omega : digit h j ≤ p),
    Nat.cast_mul, Nat.cast_sub (by omega : j ≤ n-1)]
  ring

/-- Polynomial continuation variable z, with k=−z−1. -/
def vandPoly : ℕ → ℕ → (ℕ → Polynomial ℝ) → Polynomial ℝ
  | 0, _, _ => 1
  | n+1, t, x => (∏ j ∈ range n, (x t - x (t+1+j))) * vandPoly n (t+1) x

def weightPoly (n h : ℕ) :=
  vandPoly n 0 (fun i => Polynomial.C (digit h i : ℝ) -
    Polynomial.X * Polynomial.C (i : ℝ))

lemma vandPoly_eval (n t : ℕ) {x : ℕ → Polynomial ℝ} {z : ℤ} {y : ℕ → ℤ}
    (he : ∀ j, (x j).eval (z : ℝ) = y j) :
    (vandPoly n t x).eval (z : ℝ) = vand n t y := by
  induction n generalizing t with
  | zero => simp [vand, vandPoly]
  | succ n ih =>
    rw [vandPoly, vand, Polynomial.eval_mul, Polynomial.eval_prod, ih, Int.cast_mul, Int.cast_prod]
    simp only [Polynomial.eval_sub, he, Int.cast_sub]

theorem weightPoly_eval (n h : ℕ) (z : ℤ) :
    (weightPoly n h).eval (z : ℝ) = vand n 0 (val z h 0) := by
  apply vandPoly_eval
  intro j
  simp [val]

end
end KeyLab.Kernel
