import Roots29.Bounds

/-! A uniform coefficient bound for the unnormalised weight polynomial. -/
namespace KeyLab.Full
noncomputable section
open Finset Polynomial Sparse Kernel

def coord (h j : ℕ) : ℝ[X] := C (digit h j : ℝ) - X * C (j : ℝ)

lemma one_small : Small 1 1 := by
  intro i
  cases i with
  | zero => exact ⟨1,by simp,by simp⟩
  | succ i => exact ⟨0,by simp [coeff_one],by simp⟩

lemma Small.factor {p : ℝ[X]} {B : ℤ} (hp : Small p B)
    (h i j : ℕ) (hj : j < 29) :
    Small ((coord h i - coord h (i+1+j))*p) (44*B) := by
  let a : ℤ := (digit h i : ℤ) - digit h (i+1+j)
  let b : ℤ := (j : ℤ) + 1
  have hs : coord h i - coord h (i+1+j) = C (a : ℝ) + X*C (b : ℝ) := by
    simp only [coord,a,b,Int.cast_sub,Int.cast_natCast,Int.cast_add,Int.cast_one,
      Nat.cast_add,Nat.cast_one,map_sub,map_add,map_one]
    ring
  have hab : |a| + |b| ≤ 44 := by
    have h₁ := digit_lt h i
    have h₂ := digit_lt h (i+1+j)
    have h₃ : |a| ≤ 15 := abs_le.mpr (by unfold a; omega)
    rw [abs_of_nonneg (by unfold b; omega : 0 ≤ b)]
    unfold b
    omega
  rw [hs, add_mul, mul_assoc]
  apply ((hp.mulC a).add (hp.mulC b).mulX).mono
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right hab hp.nonneg

lemma small_row {p : ℝ[X]} {B : ℤ} (hp : Small p B)
    (h t : ℕ) {r : ℕ} (hr : r ≤ 29) :
    Small ((∏ j ∈ range r, (coord h t - coord h (t+1+j))) * p) (44^r * B) := by
  induction r with
  | zero => simpa using hp
  | succ r ih =>
    rw [prod_range_succ, mul_comm _ (coord _ _ - _), mul_assoc, pow_succ', mul_assoc]
    exact (ih (by omega)).factor _ _ _ (by omega)

lemma small_vand (h t : ℕ) {n : ℕ} (hn : n ≤ 29) :
    Small (vandPoly n t (coord h)) (44^(numPairs n)) := by
  induction n generalizing t with
  | zero => simpa only [vandPoly,numPairs,pow_zero] using one_small
  | succ n ih =>
    rw [vandPoly, show numPairs (n+1) = n + numPairs n from rfl, pow_add]
    exact small_row (ih (t+1) (by omega)) h t (by omega)

lemma weight_small (h : ℕ) : Small (weightPoly 29 h) (44^406) :=
  small_vand h 0 (le_refl 29)

lemma lin_small {f : ℕ → ℝ[X]} {B : ℤ} (hf : ∀ h, Small (f h) B) (t : Tape) :
    Small (lin f t) ((mass t : ℤ)*B) := by
  induction t with
  | block n z =>
    change Small (blockSum (fun h c => c • f h) n z)
      ((blockSum (fun _ c => c.natAbs) n z : ℕ)*B)
    induction n generalizing z with
    | zero =>
      intro i
      exact ⟨0,by simp [blockSum],by simp [blockSum]⟩
    | succ n ih =>
      rw [blockSum_succ, blockSum_succ, Nat.cast_add, add_mul]
      exact ((hf _).zsmul _).add (ih _)
  | join x y hx hy =>
    change Small (lin f x + lin f y) (((mass x + mass y : ℕ) : ℤ)*B)
    rw [Nat.cast_add, add_mul]
    exact hx.add hy

theorem small_at_rank {t : Tape} (hm : mass t * 44^406 ≤ cap) :
    Small (lin (weightPoly 29) t) (cap : ℤ) := by
  apply (lin_small weight_small t).mono
  exact_mod_cast hm

end
end KeyLab.Full
