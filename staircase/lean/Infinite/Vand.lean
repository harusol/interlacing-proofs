import Infinite.Basic
import Rank29.FastProof

/-!
A rank extension adds one column to a Vandermonde. Its ten initial factors
depend on the packed input. The other factors are common to all terms.
-/
namespace KeyLab.Unbounded
noncomputable section
open Kernel Sparse Finset

lemma vanish_digit {h i : ℕ} (hh : h < 16^10) (hi : 10 ≤ i) :
    digit h i = 0 := by
  have hlt : h < 16^i := hh.trans_le (Nat.pow_le_pow_right (by decide) hi)
  rw [digit, Nat.div_eq_of_lt hlt, Nat.zero_mod]

lemma vand_append (n t : ℕ) (x : ℕ → ℤ) :
    vand (n+1) t x = vand n t x * ∏ i ∈ range n, (x (t+i) - x (t+n)) := by
  induction n generalizing t with
  | zero => simp [vand]
  | succ n ih =>
    rw [vand, ih, show vand (n+1) t x = (∏ j ∈ range n, (x t - x (t+1+j))) * vand n (t+1) x from rfl, prod_range_succ]
    rw [prod_range_succ' (fun i => x (t+i) - x (t+(n+1))) n]
    simp only [Nat.add_zero, Nat.add_assoc, Nat.add_comm 1]
    ring

def rise (n m h : ℕ) := ∏ i ∈ range n, (m*(n-i) + digit h i)

def suffix (n m : ℕ) := ∏ j ∈ range (n-10), m*(n-(10+j))

def common (n m : ℕ) := ∏ j ∈ range (n-10), suffix (10+j) m

theorem vand_step {n h : ℕ} (hn : 10 ≤ n) (hh : h < 16^10) (m : ℕ) :
    fastVand (n+1) m h = fastVand n m h * (rise n m h : ℤ) := by
  rw [fastVand_eq, fastVand_eq, vandEval_offset m h _ 0, vandEval_offset m h _ 0,
    vand_append, rise, Nat.cast_prod]
  congr 1
  refine prod_congr rfl fun i hi => ?_
  simp only [Kernel.val, Nat.zero_add, Nat.sub_zero, vanish_digit hh hn, Nat.cast_zero,
    Nat.cast_add, Nat.cast_mul, Nat.cast_sub (mem_range.mp hi).le]
  ring

lemma column_eq (n m h : ℕ) :
    column n m h = ∏ i ∈ range 10, (m*(n-i) + digit h i) := by
  have aux (k : ℕ) :
      Nat.rec (motive := fun _ => ℕ) 1
        (fun j t => t * (m*(n-j) + digit h j)) k =
      ∏ i ∈ range k, (m*(n-i) + digit h i) := by
    induction k with
    | zero => simp
    | succ k ih => rw [prod_range_succ, ← ih]
  exact aux 10

lemma rise_split {n h : ℕ} (hn : 10 ≤ n) (hh : h < 16^10) (m : ℕ) :
    rise n m h = column n m h * suffix n m := by
  rw [rise, column_eq, suffix,
    show range n = range (10 + (n-10)) by rw [Nat.add_sub_of_le hn], prod_range_add]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  rw [vanish_digit hh (by omega : 10 ≤ 10+i), Nat.add_zero]

lemma column_pos {n m : ℕ} (hn : 10 ≤ n) (hm : 0 < m) (h : ℕ) :
    0 < column n m h := by
  rw [column_eq]
  refine prod_pos fun i hi => ?_
  have := mem_range.mp hi
  exact Nat.add_pos_left (Nat.mul_pos hm (by omega)) _

lemma suffix_pos {m : ℕ} (n : ℕ) (hm : 0 < m) : 0 < suffix n m := by
  refine prod_pos fun i hi => ?_
  have := mem_range.mp hi
  exact Nat.mul_pos hm (by omega)

lemma common_pos {m : ℕ} (n : ℕ) (hm : 0 < m) : 0 < (common n m : ℤ) := by
  exact_mod_cast (show 0 < common n m from prod_pos fun _ _ => suffix_pos _ hm)

lemma front_eq (n m h : ℕ) :
    front n m h = fastVand 10 m h *
      ((∏ i ∈ range (n-10), column (10+i) m h : ℕ) : ℤ) := by
  have aux (k : ℕ) :
      Nat.rec (motive := fun _ => ℕ) 1
        (fun j r => r * column (10+j) m h) k =
      ∏ i ∈ range k, column (10+i) m h := by
    induction k with
    | zero => simp
    | succ k ih => rw [prod_range_succ, ← ih]
  rw [front,aux]
  split
  · rename_i he
    rw [he,zero_mul]
  rfl

theorem front_step {n : ℕ} (hn : 10 ≤ n) (m h : ℕ) :
    front (n+1) m h = front n m h * (column n m h : ℤ) := by
  rw [front_eq, front_eq, show n+1-10 = n-10+1 by omega, prod_range_succ,
    Nat.add_sub_of_le hn, Nat.cast_mul, mul_assoc]

theorem factor {n h : ℕ} (hn : 10 ≤ n) (hh : h < 16^10) (m : ℕ) :
    fastVand n m h = front n m h * (common n m : ℤ) := by
  induction n, hn using Nat.le_induction with
  | base => simp [front_eq, common]
  | succ n hn ih =>
    rw [vand_step hn hh, ih, rise_split hn hh, front_step hn, common, common,
      show n+1-10 = n-10+1 by omega, prod_range_succ, Nat.add_sub_of_le hn]
    push_cast
    ring

end
end KeyLab.Unbounded
