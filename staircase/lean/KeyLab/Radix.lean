import KeyLab.Kernel
import KeyLab.Pairing

/-!
Correctness of the digit operations and additive sums used in kernel reduction.
-/
namespace KeyLab.Kernel
noncomputable section
open Finset

lemma digit_lt (h i : ℕ) : digit h i < 16 := Nat.mod_lt _ (by decide)

lemma push_spec {a : ℕ} (ha : a < 16) (h : ℕ) :
    push a h % 16 = a ∧ push a h / 16 = h := by
  unfold push
  omega

lemma digit_zero (h : ℕ) : digit h 0 = h % 16 := by simp [digit]

lemma digit_succ (h i : ℕ) : digit h (i+1) = digit (h/16) i := by
  rw [digit, digit, pow_succ', Nat.div_div_eq_div_mul]

lemma digit_push_zero {a : ℕ} (ha : a < 16) (h : ℕ) : digit (push a h) 0 = a :=
  (digit_zero _).trans (push_spec ha h).1

lemma digit_push_succ {a : ℕ} (ha : a < 16) (h i : ℕ) : digit (push a h) (i+1) = digit h i := by
  rw [digit_succ, (push_spec ha h).2]

lemma setPair_zero (h a b : ℕ) : setPair h 0 a b = push a (push b (h/16/16)) := by
  rw [setPair, Nat.div_div_eq_div_mul]; simp [pow_two, Nat.mod_one]

lemma setPair_succ (h i a b : ℕ) :
    setPair h (i+1) a b = push (h%16) (setPair (h/16) i a b) := by
  rw [setPair, setPair, pow_succ', Nat.mod_mul, Nat.div_div_eq_div_mul,
    show i+1+2 = (i+2)+1 by omega, pow_succ' 16 (i+2)]
  unfold push
  ring

lemma digit_pair {a b : ℕ} (ha : a < 16) (hb : b < 16) (h i j : ℕ) :
    digit (setPair h i a b) j =
      if j=i then a else if j=i+1 then b else digit h j := by
  induction i generalizing h j with
  | zero =>
    rw [setPair_zero]
    match j with
    | 0 => exact digit_push_zero ha _
    | 1 => rw [digit_push_succ ha, digit_push_zero hb]; rfl
    | j+2 =>
      rw [digit_push_succ ha, digit_push_succ hb, digit_succ h, digit_succ (h/16)]
      simp
  | succ i ih =>
    rw [setPair_succ]
    have h₀ : h % 16 < 16 := Nat.mod_lt _ (by decide)
    cases j with
    | zero => rw [digit_push_zero h₀, digit_zero]; simp
    | succ j => rw [digit_push_succ h₀, ih, digit_succ h]; simp

@[simp] lemma forceN_eq {α : Type} (v : ℕ) (f : ℕ → α) :
    forceN v f = f v := by cases v <;> rfl

lemma total_eq {M : Type} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    total n f = ∑ j ∈ range n, f j := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [sum_range_succ, ← ih]
    rfl

lemma step_map {M N : Type} [AddCommGroup M] [AddCommGroup N]
    (φ : M →+ N) (i : ℕ) (T : ℕ → M) (h : ℕ) :
    φ (step i T h) = step i (fun d => φ (T d)) h := by
  simp only [step, total_eq, forceN_eq]
  split <;> simp [map_sum]

lemma run_map {M N : Type} [AddCommGroup M] [AddCommGroup N]
    (φ : M →+ N) (T : ℕ → M) (b : Word) (h : ℕ) :
    φ (run T b h) = run (fun d => φ (T d)) b h := by
  induction b generalizing h with
  | nil => rfl
  | cons i b ih =>
    change φ (step i (run T b) h) = step i (run (fun d => φ (T d)) b) h
    rw [step_map]
    exact congrArg (fun f => step i f h) (funext ih)

lemma rowZero_eq (m c n : ℕ) : rowZero m c n = ∏ j ∈ range n, (c+j*m) := by
  induction n with
  | zero => simp [rowZero]
  | succ n ih =>
    rw [prod_range_succ, ← ih, mul_comm]
    rfl

lemma rowZero_one (n : ℕ) : rowZero 1 1 n = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (1+n*1) * rowZero 1 1 n = _
    rw [ih, mul_one, Nat.factorial_succ, add_comm]

lemma choose_eq (d j : ℕ) : choose d j = d.choose j := by
  rw [choose, rowZero_one, rowZero_one, rowZero_one]
  split
  · rename_i h
    exact (Nat.choose_eq_factorial_div_factorial h).symm
  · rename_i h
    exact (Nat.choose_eq_zero_of_lt (by omega)).symm

lemma weight_eq (d j : ℕ) : weight d j = (-1 : ℤ)^j * d.choose j := by
  rw [weight, choose_eq]

lemma vandZero_one (n : ℕ) : (vandZero 1 n : ℤ) = normalizer n := by
  induction n with
  | zero => simp [vandZero, normalizer]
  | succ n ih =>
    change ((rowZero 1 1 n * vandZero 1 n : ℕ) : ℤ) = _
    rw [Nat.cast_mul, rowZero_one, ih, mul_comm]
    unfold normalizer
    rw [prod_range_succ]

end
end KeyLab.Kernel
