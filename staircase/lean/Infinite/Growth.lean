import Infinite.Columns
import Infinite.Numbers

/-!
For the leading monomial there is a direct geometric comparison:
(2d+b)^2 ≥ (d+b)(3d+b) for every added factor. Outside the first ten
positions the quotient is exactly 4/3.
-/
namespace KeyLab.Unbounded
noncomputable section
open Finset Sparse Kernel

lemma rise_monotone (n h : ℕ) : rise n 1 h ≤ rise n 3 h := by
  refine prod_le_prod (fun _ _ => Nat.zero_le _) fun i _ => ?_
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by decide : 1 ≤ 3)) _

lemma rise_pos {n m : ℕ} (_hn : 10 ≤ n) (hm : 0 < m) (h : ℕ) : 0 < rise n m h := by
  refine prod_pos fun i hi => ?_
  exact Nat.add_pos_left (Nat.mul_pos hm (Nat.sub_pos_of_lt (mem_range.mp hi))) _

lemma column_growth (n h : ℕ) :
    column n 1 h * column n 3 h ≤ column n 2 h ^ 2 := by
  rw [column_eq,column_eq,column_eq,← prod_mul_distrib,← prod_pow]
  refine prod_le_prod (fun _ _ => Nat.zero_le _) fun i _ => ?_
  nlinarith only [sq_nonneg (n-i)]

lemma suffix_eq (n m : ℕ) :
    suffix n m = m^(n-10) * ∏ j ∈ range (n-10), (n-(10+j)) := by
  rw [suffix,prod_mul_distrib,prod_const,card_range]

lemma small_growth {r : ℕ} (hr : 5 ≤ r) : 4 * 3^r ≤ (4 : ℕ)^r := by
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ r hr ih => rw [pow_succ,pow_succ]; omega

lemma rise_growth {n : ℕ} (hn : 29 ≤ n) :
    4 * rise n 1 leader * rise n 3 leader ≤ rise n 2 leader ^ 2 := by
  rw [rise_split (by omega) leader_lt,rise_split (by omega) leader_lt,
    rise_split (by omega) leader_lt,suffix_eq,suffix_eq,suffix_eq,one_pow,one_mul]
  let q := ∏ j ∈ range (n-10), (n-(10+j))
  calc
    _ = (column n 1 leader * column n 3 leader) * (4*3^(n-10)) * q^2 := by ring
    _ ≤ column n 2 leader ^ 2 * 4^(n-10) * q^2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (column_growth n leader) (small_growth (by omega)))
    _ = _ := by
      rw [show (4 : ℕ)^(n-10) = (2^(n-10))^2 by
        rw [← pow_mul,Nat.mul_comm,pow_mul];rfl]
      ring

def Dominates (n : ℕ) : Prop :=
  0 < M n 1 ∧ 0 < M n 2 ∧ M n 1 ≤ M n 3 ∧
    (2 : ℤ)^(2*n+24) * M n 1 * M n 3 ≤ M n 2 ^ 2

theorem growth {n : ℕ} (hn : 29 ≤ n) : Dominates n := by
  induction n, hn using Nat.le_induction with
  | base =>
    exact ⟨growth_start.1, by decide +kernel, growth_start.2.1, growth_start.2.2⟩
  | succ n hn ih =>
    obtain ⟨hx,hy,hxz,hg⟩ := ih
    have hx' : 0 < (rise n 1 leader : ℤ) := by
      exact_mod_cast rise_pos (by omega : 10 ≤ n) (by decide : 0 < 1) leader
    have hy' : 0 < (rise n 2 leader : ℤ) := by
      exact_mod_cast rise_pos (by omega : 10 ≤ n) (by decide : 0 < 2) leader
    have hz := hx.trans_le hxz
    have hr : (rise n 1 leader : ℤ) ≤ rise n 3 leader := by
      exact_mod_cast rise_monotone n leader
    have ht : 4 * (rise n 1 leader : ℤ) * rise n 3 leader ≤ (rise n 2 leader : ℤ)^2 := by
      exact_mod_cast rise_growth hn
    unfold Dominates
    rw [M_step (by omega),M_step (by omega),M_step (by omega)]
    refine ⟨mul_pos hx hx',mul_pos hy hy',mul_le_mul hxz hr hx'.le hz.le,?_⟩
    rw [show 2*(n+1)+24 = (2*n+24)+2 by omega,pow_add]
    calc
      _ = (2^(2*n+24) * M n 1 * M n 3) * (4 * (rise n 1 leader : ℤ) * rise n 3 leader) := by ring
      _ ≤ (M n 2)^2 * (rise n 2 leader : ℤ)^2 := by
        exact mul_le_mul hg ht (by positivity) (sq_nonneg _)
      _ = _ := by ring

end
end KeyLab.Unbounded
