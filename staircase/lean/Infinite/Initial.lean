import Infinite.Growth
import Infinite.Packet

/-! The initial integer inequalities and their transfer to every later rank. -/
namespace KeyLab.Unbounded
noncomputable section
open Kernel Sparse

def V (n m : ℕ) := exactSample Sparse.Lower.b21.all n m
def U (n m : ℕ) := -exactSample Sparse.Upper.b21.all n m

lemma separated.scale {n : ℕ} {a b c d x y r s : ℤ} (h : separated n a b c d x y)
    (hr : 0 < r) (hs : 0 < s) :
    separated n (a*r) (b*s) (c*r) (d*s) (x*r) (y*s) := by
  obtain ⟨ha,hb,hc,hd,h⟩ := h
  refine ⟨mul_pos ha hr,mul_pos hb hs,mul_pos hc hr,mul_pos hd hs,?_⟩
  nlinarith only [mul_lt_mul_of_pos_right h (mul_pos hr hs)]

theorem finite_separation {n : ℕ} (hn : 29 ≤ n) (hn' : n < 100) :
    separated n (V n 1) (V n 2) (U n 1) (U n 2) (M n 1) (M n 2) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hn
  have hi : i < 71 := by omega
  have ht := finite_tests
  rw [checkRange,List.all_eq_true] at ht
  have h := ht i (List.mem_range.mpr hi)
  rw [forceN_eq,tableTest,decide_eq_true_eq] at h
  unfold V U M wgt
  rw [batch_sample Lower.support hi,batch_sample Lower.support hi,
    batch_sample Upper.support hi,batch_sample Upper.support hi,← neg_mul,← neg_mul,
    Lower.samples1,Lower.samples2,Upper.samples1,Upper.samples2,
    factor (by omega) leader_lt,factor (by omega) leader_lt]
  exact h.scale (common_pos _ (by decide)) (common_pos _ (by decide))

lemma first_start {t : Tape} (hv : valid t = true)
    (hs : value (batch 1 t) 0 ≤ 2 * front 29 1 leader) :
    massAt t 29 1 ≤ 2 * M 29 1 := by
  rw [batch_mass hv (by decide), M,wgt,factor (by decide) leader_lt,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hs (common_pos _ (by decide)).le

lemma tail_start {t : Tape} (hv : valid t = true) {m : ℕ} (hm : 0 < m)
    (hs : 10 * value (batch m t) 72 ≤ front 100 m runner) :
    10 * residue t 100 m ≤ L 100 m := by
  rw [batch_residue hv hm, L,wgt,factor (by decide) runner_lt,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hs (common_pos _ hm).le

theorem V₁ {n : ℕ} (hn : 29 ≤ n) : V n 1 ≤ 2 * M n 1 := by
  have hs := first_start Lower.support (by rw [Lower.samples1]; exact abs_start.1)
  exact (le_abs_self _).trans (mass_bound Lower.support hs hn)

theorem U₁ {n : ℕ} (hn : 29 ≤ n) : U n 1 ≤ 2 * M n 1 := by
  have hs := first_start Upper.support (by rw [Upper.samples1]; exact abs_start.2)
  exact (neg_le_abs _).trans (mass_bound Upper.support hs hn)

theorem V₃ {n : ℕ} (hn : 29 ≤ n) : |V n 3| ≤ 256 * M n 3 := by
  have hs := Lower.third
  rw [third_eq] at hs
  exact mass_bound Lower.support hs hn

theorem U₃ {n : ℕ} (hn : 29 ≤ n) : |U n 3| ≤ 256 * M n 3 := by
  have hs := Upper.third
  rw [third_eq] at hs
  rw [U,abs_neg]
  exact mass_bound Upper.support hs hn

theorem V_error {n m : ℕ} (hn : 100 ≤ n) (hm : m = 1 ∨ m = 2) :
    10 * |V n m - M n m - L n m| ≤ L n m := by
  have hs : 10 * value (batch m Sparse.Lower.b21.all) 72 ≤ front 100 m runner := by
    rcases hm with rfl|rfl
    · rw [Lower.samples1]; exact residual_start.1
    rw [Lower.samples2]; exact residual_start.2.2.1
  have h := residue_bound Lower.support (tail_start Lower.support (by omega) hs) hn
  rw [Lower.first,Lower.second,one_mul,one_mul] at h
  exact h

theorem U_error {n m : ℕ} (hn : 100 ≤ n) (hm : m = 1 ∨ m = 2) :
    10 * |U n m - M n m| ≤ L n m := by
  have hs : 10 * value (batch m Sparse.Upper.b21.all) 72 ≤ front 100 m runner := by
    rcases hm with rfl|rfl
    · rw [Upper.samples1]; exact residual_start.2.1
    rw [Upper.samples2]; exact residual_start.2.2.2
  have h := residue_bound Upper.support (tail_start Upper.support (by omega) hs) hn
  rw [Upper.first,Upper.second,neg_one_mul,zero_mul,sub_zero] at h
  rw [U,← abs_neg,neg_sub,sub_neg_eq_add,add_comm]
  rwa [sub_neg_eq_add] at h

end
end KeyLab.Unbounded
