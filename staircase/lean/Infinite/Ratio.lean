import Infinite.Initial

/-!
The two leading monomials differ only at position 9 (zero-based).
Their relative growth gives an elementary induction from rank 100.
-/
namespace KeyLab.Unbounded
noncomputable section
open Finset Sparse Kernel

def prefixFactor (n m : ℕ) : ℤ :=
  ((∏ i ∈ range 9, (m*(n-i) + 3)) * suffix n m : ℕ)

lemma prefix_pos (n : ℕ) {m : ℕ} (hm : 0 < m) : 0 < prefixFactor n m := by
  unfold prefixFactor
  exact_mod_cast Nat.mul_pos (prod_pos fun _ _ => Nat.succ_pos _) (suffix_pos n hm)

lemma special_rise {h n : ℕ} (hn : 10 ≤ n) (hh : h = leader ∨ h = runner) (m : ℕ) :
    (rise n m h : ℤ) = prefixFactor n m * ((m : ℤ) * ↑(n-9) + digit h 9) := by
  have h₀ : h < 16^10 := hh.elim (fun e => e.symm ▸ leader_lt) (fun e => e.symm ▸ runner_lt)
  have h₁ : (∏ i ∈ range 9, (m*(n-i)+digit h i)) =
      ∏ i ∈ range 9, (m*(n-i)+3) := by
    refine prod_congr rfl fun i hi => ?_
    obtain ⟨ha,hb⟩ := first_digits (mem_range.mp hi)
    rcases hh with rfl|rfl
    · rw [ha]
    rw [hb]
  rw [rise_split hn h₀,column_eq,prod_range_succ _ 9,h₁,prefixFactor]
  push_cast
  ring

lemma M_advance {n : ℕ} (hn : 10 ≤ n) (m : ℕ) :
    M (n+1) m = M n m * prefixFactor n m * ((m : ℤ) * ↑(n-9)+2) := by
  rw [M_step hn,special_rise hn (Or.inl rfl),leader_last,← mul_assoc]
  norm_num

lemma L_advance {n : ℕ} (hn : 10 ≤ n) (m : ℕ) :
    L (n+1) m = L n m * prefixFactor n m * ((m : ℤ) * ↑(n-9)+1) := by
  rw [L_step hn,special_rise hn (Or.inr rfl),runner_last,← mul_assoc]
  norm_num

def Ratios (n : ℕ) : Prop :=
  0 < L n 1 ∧ L n 1 ≤ M n 1 ∧ 0 < L n 2 ∧ L n 2 ≤ M n 2 ∧
  2 * L n 1 * M n 2 ≤ L n 2 * M n 1 ∧ 16 * M n 1 < 2^n * L n 1

lemma base_ratios : Ratios 100 := by
  obtain ⟨ha,hab,hc,hcd,hr,hp⟩ := ratio_start
  have x := common_pos 100 (by decide : 0 < 1)
  have y := common_pos 100 (by decide : 0 < 2)
  unfold Ratios M L wgt
  rw [factor (by decide) runner_lt, factor (by decide) leader_lt,
    factor (by decide) runner_lt, factor (by decide) leader_lt]
  refine ⟨mul_pos ha x,mul_le_mul_of_nonneg_right hab x.le,
    mul_pos hc y,mul_le_mul_of_nonneg_right hcd y.le,?_,?_⟩
  · nlinarith only [mul_le_mul_of_nonneg_right hr (mul_pos x y).le]
  nlinarith only [mul_lt_mul_of_pos_right hp x]

lemma ratios_step {n : ℕ} (hn : 100 ≤ n) (h : Ratios n) : Ratios (n+1) := by
  obtain ⟨ha,hab,hc,hcd,hr,hp⟩ := h
  have hb := ha.trans_le hab
  have hd := hc.trans_le hcd
  have hx := prefix_pos n (by decide : 0 < 1)
  have hy := prefix_pos n (by decide : 0 < 2)
  have hn' : 10 ≤ n := by omega
  let d : ℤ := ↑(n-9)
  have hd' : 0 ≤ d := Int.natCast_nonneg _
  have he : (d+1)*(2*d+2) ≤ (2*d+1)*(d+2) := by linarith
  unfold Ratios
  rw [L_advance hn',M_advance hn',L_advance hn',M_advance hn']
  norm_num only [Nat.cast_one,Nat.cast_ofNat,one_mul]
  refine ⟨by positivity,?_,by positivity,?_,?_,?_⟩
  · gcongr; norm_num
  · gcongr; norm_num
  · calc
      _ = (2*L n 1*M n 2) * (prefixFactor n 1*prefixFactor n 2) * ((d+1)*(2*d+2)) := by ring
      _ ≤ (L n 2*M n 1) * (prefixFactor n 1*prefixFactor n 2) * ((2*d+1)*(d+2)) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_right hr (mul_pos hx hy).le)
          he (by positivity) (by positivity)
      _ = _ := by ring
  calc
    _ = (16*M n 1)*prefixFactor n 1*(d+2) := by ring
    _ < (2^n*L n 1)*prefixFactor n 1*(d+2) :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hp hx) (by positivity)
    _ ≤ (2^n*L n 1)*prefixFactor n 1*(2*(d+1)) :=
      mul_le_mul_of_nonneg_left (by omega) (by positivity)
    _ = _ := by rw [pow_succ]; ring

theorem ratios {n : ℕ} (hn : 100 ≤ n) : Ratios n := by
  induction n, hn using Nat.le_induction with
  | base => exact base_ratios
  | succ n hn ih => exact ratios_step hn ih

end
end KeyLab.Unbounded
