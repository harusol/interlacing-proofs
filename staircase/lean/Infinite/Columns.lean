import Infinite.Tapes
import Mathlib.Tactic.GCongr

/-! Comparison of the multiplicative factors added on passing from n to n+1. -/
namespace KeyLab.Unbounded
noncomputable section
open Sparse Kernel Finset

lemma leader_lt : leader < 16^10 := by decide +kernel
lemma runner_lt : runner < 16^10 := by decide +kernel
lemma first_digits {i : ℕ} (hi : i < 9) :
    digit leader i = 3 ∧ digit runner i = 3 := by
  have h : (List.range 9).all (fun i => decide (digit leader i = 3 ∧ digit runner i = 3)) =
      true := by decide +kernel
  exact of_decide_eq_true ((List.all_eq_true.mp h) i (List.mem_range.mpr hi))

lemma leader_last : digit leader 9 = 2 := by decide +kernel
lemma runner_last : digit runner 9 = 1 := by decide +kernel

lemma rise_le {n h : ℕ} (hn : 10 ≤ n) (hp : supported h = true) (m : ℕ) :
    rise n m h ≤ rise n m leader := by
  rw [rise_split hn (packed_lt hp), rise_split hn leader_lt, column_eq, column_eq]
  refine Nat.mul_le_mul_right _ (prod_le_prod (fun _ _ => Nat.zero_le _) ?_)
  intro i hi
  exact Nat.add_le_add_left (under_leader hp (mem_range.mp hi)) _

def slot (n m h i : ℕ) := m*(n-i) + digit h i

lemma column_pair {i j : ℕ} (hi : i < j) (hj : j < 4) (n m h : ℕ) :
    column n m h = (∏ k ∈ ((range 9).erase i).erase j, slot n m h k) *
      (slot n m h j * slot n m h i * slot n m h 9) := by
  have hj' : j ∈ (range 9).erase i := mem_erase.mpr ⟨hi.ne',mem_range.mpr (by omega)⟩
  rw [column_eq]
  change (∏ k ∈ range (9+1), slot n m h k) = _
  rw [prod_range_succ,← prod_erase_mul _ (slot n m h) (mem_range.mpr (by omega : i < 9)),
    ← prod_erase_mul _ (slot n m h) hj']
  ring

lemma two_losses {a b c : ℕ} (ha : a ≤ 2*c) (hb : b ≤ 2*c) :
    a*b*(c+1) ≤ (a+1)*(b+1)*c := by
  nlinarith only [Nat.mul_le_mul_left b ha,Nat.mul_le_mul_left a hb,Nat.zero_le c]

lemma column_le_runner {n h : ℕ} (hn : 29 ≤ n) (hp : supported h = true)
    (he : ¬ (h = leader ∨ h = runner)) (m : ℕ) :
    column n m h ≤ column n m runner := by
  obtain ⟨i,j,hi,hj,h₁,h₂⟩ := defects hp he
  have h₃ := under_leader hp (by decide : 9 < 10)
  rw [leader_last] at h₃
  have small (k : ℕ) (hk : digit h k < 3) :
      slot n m h k ≤ 2 * slot n m runner 9 := by
    have hmn : m*(n-k) ≤ m*(2*(n-9)) :=
      Nat.mul_le_mul_left _ (by omega)
    rw [slot,slot,runner_last]
    nlinarith only [hmn,hk]
  rw [column_pair hi hj, column_pair hi hj]
  refine Nat.mul_le_mul (prod_le_prod (fun _ _ => Nat.zero_le _) ?_) ?_
  · intro k hk
    have hk' := mem_range.mp (mem_erase.mp (mem_erase.mp hk).2).2
    have h := under_leader hp (by omega : k < 10)
    rw [(first_digits hk').1] at h
    rw [slot,slot,(first_digits hk').2]
    omega
  calc
    _ ≤ slot n m h j * slot n m h i * (slot n m runner 9 + 1) := by
      apply Nat.mul_le_mul_left
      rw [slot,slot,runner_last]
      omega
    _ ≤ _ := two_losses (small j h₂) (small i h₁)
    _ ≤ _ := by
      apply Nat.mul_le_mul_right
      apply Nat.mul_le_mul
      · rw [slot,slot,(first_digits (by omega : j < 9)).2]; omega
      rw [slot,slot,(first_digits (by omega : i < 9)).2]; omega

lemma rise_le_runner {n h : ℕ} (hn : 29 ≤ n) (hp : supported h = true)
    (he : ¬ (h = leader ∨ h = runner)) (m : ℕ) :
    rise n m h ≤ rise n m runner := by
  rw [rise_split (by omega) (packed_lt hp),rise_split (by omega) runner_lt]
  exact Nat.mul_le_mul_right _ (column_le_runner hn hp he m)

lemma mass_step {t : Tape} (hv : valid t = true) {n : ℕ} (hn : 10 ≤ n) (m : ℕ) :
    massAt t (n+1) m ≤ massAt t n m * rise n m leader := by
  rw [massAt,massAt,tape_mul]
  apply tape_mono
  intro h c hx
  have hp := acceptable hv hx
  rw [wgt,vand_step hn (packed_lt hp),← mul_assoc,abs_mul,abs_of_nonneg (Int.natCast_nonneg _)]
  exact mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (rise_le hn hp m)) (abs_nonneg _)

lemma residue_step {t : Tape} (hv : valid t = true) {n : ℕ} (hn : 29 ≤ n) (m : ℕ) :
    residue t (n+1) m ≤ residue t n m * rise n m runner := by
  rw [residue,residue,tape_mul]
  apply tape_mono
  intro h c hx
  have hp := acceptable hv hx
  rw [wgt,vand_step (by omega) (packed_lt hp),← mul_assoc,
    residual_mul (Int.natCast_nonneg _),residual_eq,residual_eq]
  split
  · simp
  rename_i he
  exact mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (rise_le_runner hn hp he m)) (abs_nonneg _)

lemma M_step {n : ℕ} (hn : 10 ≤ n) (m : ℕ) :
    M (n+1) m = M n m * rise n m leader := vand_step hn leader_lt m

lemma L_step {n : ℕ} (hn : 10 ≤ n) (m : ℕ) :
    L (n+1) m = L n m * rise n m runner := vand_step hn runner_lt m

theorem mass_bound {t : Tape} (hv : valid t = true) {m : ℕ} {x : ℤ}
    (base : massAt t 29 m ≤ x * M 29 m) {n : ℕ} (hn : 29 ≤ n) :
    |exactSample t n m| ≤ x * M n m := by
  apply (mass_estimate _ _ _).trans
  induction n, hn using Nat.le_induction with
  | base => exact base
  | succ n hn ih =>
    rw [M_step (by omega),← mul_assoc]
    exact (mass_step hv (by omega) _).trans (mul_le_mul_of_nonneg_right ih (Int.natCast_nonneg _))

theorem residue_bound {t : Tape} (hv : valid t = true) {m : ℕ}
    (base : 10 * residue t 100 m ≤ L 100 m) {n : ℕ} (hn : 100 ≤ n) :
    10 * |exactSample t n m - coeff t leader * M n m - coeff t runner * L n m| ≤ L n m := by
  apply (mul_le_mul_of_nonneg_left (residue_estimate _ _ _) (by decide : (0 : ℤ) ≤ 10)).trans
  induction n, hn using Nat.le_induction with
  | base => exact base
  | succ n hn ih =>
    rw [L_step (by omega)]
    refine (mul_le_mul_of_nonneg_left (residue_step hv (by omega) _) (by decide : (0 : ℤ) ≤ 10)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ih (Int.natCast_nonneg _)

end
end KeyLab.Unbounded
