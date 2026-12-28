import Infinite.Ratio
import Infinite.Gap

/-!
All comparisons are made over the integers. At and above 100 the two
absolute-error bounds suffice for a positive determinant. Below 100 the
determinant is checked by the finite table.
-/
namespace KeyLab.Unbounded
noncomputable section

lemma box {v u x y : ℤ} (hy : 0 < y) (hxy : y ≤ x)
    (hv : 10 * |v-x-y| ≤ y) (hu : 10 * |u-x| ≤ y) :
    0 < v ∧ 0 < u ∧ 8*y ≤ 10*(v-u) ∧ 10*(v-u) ≤ 12*y ∧
    9*x ≤ 10*u ∧ 10*u ≤ 11*x := by
  have hp := le_abs_self (v-x-y)
  have hn := neg_le_abs (v-x-y)
  have hp' := le_abs_self (u-x)
  have hn' := neg_le_abs (u-x)
  repeat' first | constructor | linarith

theorem tail_separation {n : ℕ} (hn : 100 ≤ n) :
    separated n (V n 1) (V n 2) (U n 1) (U n 2) (M n 1) (M n 2) := by
  obtain ⟨ha,hab,hc,hcd,hr,hp⟩ := ratios hn
  obtain ⟨hv₁,hu₁,h₁,h₂,h₃,_⟩ := box ha hab
    (V_error hn (Or.inl rfl)) (U_error hn (Or.inl rfl))
  obtain ⟨hv₂,hu₂,h₄,_,_,h₅⟩ := box hc hcd
    (V_error hn (Or.inr rfl)) (U_error hn (Or.inr rfl))
  have hb := ha.trans_le hab
  have hd := hc.trans_le hcd
  have hpos : 0 ≤ 10*(V n 2-U n 2) := (by positivity : (0 : ℤ) ≤ 8 * L n 2).trans h₄
  have h₆ := mul_le_mul h₄ h₃ (by positivity) hpos
  have h₇ := mul_le_mul h₂ h₅ (by positivity) (by positivity)
  have hmain : 12 * L n 1 * M n 2 ≤ 100 * (V n 2*U n 1-U n 2*V n 1) := by
    nlinarith only [h₆,h₇,hr]
  refine ⟨hv₁,hv₂,hu₁,hu₂,?_⟩
  nlinarith only [mul_pos hb hd,mul_lt_mul_of_pos_right hp hd,
    mul_le_mul_of_nonneg_left hmain (show 0 ≤ (2 : ℤ)^n by positivity)]

theorem separation {n : ℕ} (hn : 29 ≤ n) :
    separated n (V n 1) (V n 2) (U n 1) (U n 2) (M n 1) (M n 2) :=
  (lt_or_ge n 100).elim (finite_separation hn) tail_separation

def lower (n : ℕ) : Triple := ⟨V n 1,V n 2,V n 3⟩
def upper (n : ℕ) : Triple := ⟨U n 1,U n 2,U n 3⟩

theorem positive_gap {n : ℕ} (hn : 29 ≤ n) : 0 < gap (lower n) (upper n) := by
  obtain ⟨ha,hb,hc,hd,hsep⟩ := separation hn
  obtain ⟨hx,hy,hxz,hg⟩ := growth hn
  have he : (2 : ℤ)^(2*n+24) = 2^24 * (2^n)^2 := by
    rw [Nat.add_comm,pow_add,Nat.mul_comm,pow_mul]
  rw [he] at hg
  exact gap_bound (p := 2^n) (by positivity) hx hy hxz hg ha hc hd
    (V₁ hn) (U₁ hn) (V₃ hn) (U₃ hn) hsep

end
end KeyLab.Unbounded
