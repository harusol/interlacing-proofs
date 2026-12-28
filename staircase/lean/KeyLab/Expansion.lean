import KeyLab.Monomials
import KeyLab.Short34

/-!
Expansion of the three nonzero shape digits. All sums are finite and all
signs come from the ordinary binomial theorem and the verified transitions.
-/
namespace KeyLab.Kernel
noncomputable section
open MvPolynomial Finset

def scaled {M : Type} [AddCommGroup M] (z : ℤ) (f : M) := z • f

lemma scaled_poly (z : ℤ) (f : Poly) : scaled z f = C z * f := by
  rw [scaled, zsmul_eq_mul]
  congr 1

lemma triple_map {M N : Type} [AddCommGroup M] [AddCommGroup N]
    (φ : M →+ N) (a b c : ℕ) (f : ℕ → M) :
    φ (triple scaled a b c f) = triple scaled a b c (fun d => φ (f d)) := by
  simp only [triple, slice, total_eq, scaled, map_sum, map_zsmul]

def pureTail (n p : ℕ) : Poly := ∏ j ∈ range n, X (3+j)^p

lemma atom_three {x y z : ℕ} (hx : x < 16) (hy : y < 16) (hz : z < 16) (n p : ℕ) :
    atom (3+n) p (push x (push y z)) =
      (X 0^(p-x) * X 1^(p-y) * X 2^(p-z)) * pureTail n p := by
  have hz' : digit z 0 = z := by rw [digit_zero, Nat.mod_eq_of_lt hz]
  have ht (j : ℕ) : digit z (j+1) = 0 := by
    rw [digit_succ, Nat.div_eq_of_lt hz]
    simp [digit]
  rw [atom, prod_range_add, prod_range_succ _ 2, prod_range_succ _ 1, prod_range_one,
    digit_push_zero hx, digit_push_succ hx, digit_push_zero hy, digit_push_succ hx,
    digit_push_succ hy, hz']
  congr 1
  refine prod_congr rfl fun j _ => ?_
  rw [show 3+j = j+1+1+1 by omega, digit_push_succ hx, digit_push_succ hy, ht, Nat.sub_zero]

lemma shape_three (a b c n p : ℕ) :
    shape (3+n) p (three a b c) =
      (cell p 0 a * cell p 1 b * cell p 2 c) * pureTail n p := by
  rw [shape, prod_range_add, prod_range_succ _ 2, prod_range_succ _ 1, prod_range_one]
  congr 1
  refine prod_congr rfl fun j _ => ?_
  have h : three a b c (3+j) = 0 := by rw [Nat.add_comm]; rfl
  rw [h, cell, pow_zero, one_mul, Nat.sub_zero]

lemma cell_sum {p d : ℕ} (hd : d ≤ p) (i : ℕ) :
    cell p i d = ∑ j ∈ range (d+1), C (weight d j) * X i^(p-j) := by
  rw [cell, sub_eq_add_neg, add_comm, add_pow, sum_mul]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  rw [weight_eq, map_mul, map_pow, map_neg, map_one, C_eq_coe_nat,
    show p-j = d-j+(p-d) by omega, pow_add]
  ring

theorem shape_expansion {p a b c : ℕ} (hp : 15 ≤ p)
    (ha : a < 16) (hb : b < 16) (hc : c < 16) (n : ℕ) :
    shape (3+n) p (three a b c) = triple scaled a b c (atom (3+n) p) := by
  rw [shape_three, cell_sum (by omega : a ≤ p), cell_sum (by omega : b ≤ p),
    cell_sum (by omega : c ≤ p)]
  simp only [triple, slice, total_eq, sum_mul, scaled_poly]
  refine sum_congr rfl fun x hx => ?_
  rw [mem_range] at hx
  rw [mul_sum (range (b+1)), sum_mul, sum_mul, mul_sum (range (b+1))]
  refine sum_congr rfl fun y hy => ?_
  rw [mem_range] at hy
  simp only [mul_sum, sum_mul]
  refine sum_congr rfl fun z hz => ?_
  rw [mem_range] at hz
  rw [atom_three (by omega : x < 16) (by omega : y < 16) (by omega : z < 16)]
  ring

theorem expand_word {n p a b c : ℕ} {w : Word} (hw : Valid (3+n) w)
    (hp : 15 ≤ p) (ha : a < 16) (hb : b < 16) (hc : c < 16) :
    act w (shape (3+n) p (three a b c)) =
      triple scaled a b c (run (atom (3+n) p) w.reverse) := by
  rw [shape_expansion hp ha hb hc]
  change action w _ = _
  rw [triple_map]
  congr 1
  funext h
  have hh := run_atom (valid_reverse hw) hp h
  rw [List.reverse_reverse] at hh
  exact hh

end
end KeyLab.Kernel
