import KeyLab.Radix

/-!
The local transition of the integer evaluator agrees with the isobaric
divided difference on the actual monomial, in both orders of the exponents.
-/
namespace KeyLab.Kernel
noncomputable section
open Finset MvPolynomial

def geom (i d : ℕ) : Poly :=
  ∑ j ∈ range d, X (i+1)^j * X i^(d-1-j)

lemma geom_spec (i d : ℕ) : (X i - X (i+1)) * geom i d = X i^d - X (i+1)^d := by
  rw [geom, ← neg_sub (X (i+1) : Poly) (X i), neg_mul, mul_comm, geom_sum₂_mul, neg_sub]

lemma D_X (i d : ℕ) : D i (X i^d) = geom i (d+1) := by
  apply D_unique
  rw [geom_spec, map_pow, rename_X, s_left, pow_succ', pow_succ']

lemma D_Y (i d : ℕ) : D i (X (i+1)^(d+1)) = -(X i * X (i+1) * geom i d) := by
  apply D_unique
  rw [map_pow, rename_X, s_right, mul_neg, mul_left_comm _ (X i * X (i+1)), geom_spec,
    pow_succ, pow_succ]
  ring

def xy (i p a b : ℕ) : Poly := X i^(p-a) * X (i+1)^(p-b)

lemma xy_sym (i p a : ℕ) : σ i (xy i p a a) = xy i p a a := by
  rw [xy, map_mul, map_pow, map_pow, rename_X, rename_X, s_left, s_right, mul_comm]

lemma D_xy_up {p a b : ℕ} (i : ℕ) (hab : a ≤ b) (hb : b ≤ p) :
    D i (xy i p a b) =
      ∑ k ∈ range (b+1-a), xy i p (a+k) (a+b-(a+k)) := by
  have hf : xy i p a b = xy i p b b * X i^(b-a) := by
    rw [xy, xy, show p-a = p-b+(b-a) by omega, pow_add]
    ring
  rw [hf, D_mul (xy_sym _ _ _), D_X, geom, mul_sum, show b-a+1 = b+1-a by omega]
  refine sum_congr rfl fun k hk => ?_
  rw [mem_range] at hk
  rw [xy, xy, show p-(a+k) = p-b+(b+1-a-1-k) by omega,
    show p-(a+b-(a+k)) = p-b+k by omega, pow_add, pow_add]
  ring

lemma D_xy_down {p a b : ℕ} (i : ℕ) (hab : b < a) (ha : a ≤ p) :
    D i (xy i p a b) =
      -(∑ k ∈ range (a-1-b), xy i p (b+1+k) (a+b-(b+1+k))) := by
  have hf : xy i p a b = xy i p a a * X (i+1)^(a-1-b+1) := by
    rw [xy, xy, show p-b = p-a+(a-1-b+1) by omega, pow_add]
    ring
  rw [hf, D_mul (xy_sym _ _ _), D_Y, mul_neg, ← mul_assoc (xy i p a a), geom, mul_sum]
  congr 1
  refine sum_congr rfl fun k hk => ?_
  rw [mem_range] at hk
  rw [xy, xy, show p-(b+1+k) = p-a+1+(a-1-b-1-k) by omega,
    show p-(a+b-(b+1+k)) = p-a+1+k by omega, pow_add (X i : Poly) (p-a+1),
    pow_add (X (i+1) : Poly) (p-a+1), pow_succ (X i : Poly) (p-a), pow_succ (X (i+1) : Poly) (p-a)]
  ring

/-- Packed digits encode the nonnegative deficits p−exponent. -/
def atom (n p h : ℕ) : Poly := ∏ j ∈ range n, X j^(p-digit h j)

def outside (n p i h : ℕ) : Poly :=
  ∏ j ∈ ((range n).erase i).erase (i+1), X j^(p-digit h j)

lemma atom_split {n i : ℕ} (hi : i+1 < n) (p h : ℕ) :
    atom n p h = outside n p i h * xy i p (digit h i) (digit h (i+1)) :=
  pair_decomp hi (fun j => X j^(p-digit h j))

lemma outside_sym (n p i h : ℕ) : σ i (outside n p i h) = outside n p i h := by
  apply pair_invariant
  intro j hj hj'
  rw [map_pow, rename_X, s_out hj hj']

lemma atom_change {n i a b : ℕ} (hi : i+1 < n) (p h : ℕ) (ha : a < 16) (hb : b < 16) :
    atom n p (setPair h i a b) = outside n p i h * xy i p a b := by
  have he : outside n p i (setPair h i a b) = outside n p i h := by
    refine prod_congr rfl fun j hj => ?_
    obtain ⟨hj', hj⟩ := mem_erase.mp hj
    rw [digit_pair ha hb, if_neg (mem_erase.mp hj).1, if_neg hj']
  rw [atom_split hi, he, digit_pair ha hb, digit_pair ha hb, if_pos rfl,
    if_neg (by omega : i+1 ≠ i), if_pos rfl]

theorem step_atom {n p i : ℕ} (hi : i+1 < n) (hp : 15 ≤ p) (h : ℕ) :
    D i (atom n p h) = step i (atom n p) h := by
  have ha := digit_lt h i
  have hb := digit_lt h (i+1)
  rw [atom_split hi p h, D_mul (outside_sym _ _ _ _)]
  simp only [step, total_eq, forceN_eq]
  split
  · rename_i hab
    rw [D_xy_up _ hab (by omega), mul_sum]
    refine sum_congr rfl fun k hk => ?_
    rw [mem_range] at hk
    exact (atom_change hi p h (by omega) (by omega)).symm
  · rename_i hab
    rw [D_xy_down _ (by omega) (by omega), mul_neg, mul_sum]
    congr 1
    refine sum_congr rfl fun k hk => ?_
    rw [mem_range] at hk
    exact (atom_change hi p h (by omega) (by omega)).symm

def action (b : Word) : Poly →+ Poly where
  toFun := act b
  map_zero' := act_zero b
  map_add' := act_add b

theorem run_atom {n p : ℕ} {b : Word} (hb : Valid n b) (hp : 15 ≤ p) (h : ℕ) :
    act b.reverse (atom n p h) = run (atom n p) b h := by
  induction b generalizing h with
  | nil => rfl
  | cons i b ih =>
    rw [List.reverse_cons, act_append, act, act, step_atom hb.head hp]
    change action b.reverse (step i (atom n p) h) = step i (run (atom n p) b) h
    rw [step_map]
    exact congrArg (fun f => step i f h) (funext (ih hb.tail))

end
end KeyLab.Kernel
