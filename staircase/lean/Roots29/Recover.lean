import Roots29.Series

/-!
Recover every numerator coefficient from the proved high-radix identity.
The arithmetic for the specific permutations is separate from this argument.
-/
namespace KeyLab.Full
noncomputable section
open Polynomial Finset Sparse Kernel

def Passes (f : ℕ → Bool) (n : ℕ) : Prop := ∀ i, i < n → f i = true

lemma checks_sound {f : ℕ → Bool} {lo count : ℕ} (h : checks f lo count = true) :
    ∀ i, i < count → f (lo+i) = true := by
  induction count with
  | zero => simp
  | succ n ih =>
    change (checks f lo n && forceN (lo+n) f) = true at h
    obtain ⟨hs,ht⟩ := Bool.and_eq_true_iff.mp h
    rw [forceN_eq] at ht
    intro i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hl
    · exact ht
    exact ih hs i hl

lemma begins {f : ℕ → Bool} {count : ℕ} (h : checks f 0 count = true) :
    Passes f count := by
  intro i hi
  simpa only [Nat.zero_add] using checks_sound h i hi

lemma more {f : ℕ → Bool} {lo count : ℕ} (hl : Passes f lo)
    (hr : checks f lo count = true) : Passes f (lo+count) := by
  intro i hi
  by_cases hm : i < lo
  · exact hl i hm
  simpa only [Nat.add_sub_of_le (le_of_not_gt hm)] using checks_sound hr (i-lo) (by omega)

theorem recover_A {w : Perm} {t : Tape} {a v : Coefs} {d : ℕ} {s : ℤ}
    (hw : InRank 29 w) (he : dual 28 hw = lin (atom 29 28) t)
    (ht : lin (weightPoly 29) t = poly (original a))
    (hs : s = (vandZero 1 29 : ℤ) * (-1 : ℤ)^(numPairs 29+d))
    (hv : Passes (testValue (original a) s v d) (d+1)) (m : ℕ) (hm : m ≤ d) :
    A (specPoly hw) d m = ((item v (d-m) 0 : ℤ) : ℝ) := by
  apply Sparse.certified hw (by decide : 15 ≤ 28) he
  have ht' := Sparse.weight_eval 29 m t
  rw [ht, poly_eval] at ht'
  have hi : horner m (original a) = exactSample t 29 m := by exact_mod_cast ht'
  have heq : horner m (original a) = s * item v (d-m) 0 := eq_of_beq (hv m (by omega))
  rw [← hi, heq, hs, mul_assoc]

lemma item_drop (v : Coefs) (i j : ℕ) :
    item (v.drop i) j 0 = item v (i+j) 0 := by
  induction i generalizing v with
  | zero => simp
  | succ i ih =>
    cases v with
    | nil => simp [item_nil]
    | cons c cs =>
      rw [List.drop_succ_cons, Nat.succ_add, item_succ, ih]

lemma dot_eq (v : Coefs) (d k : ℕ) :
    dot d v k = ∑ j ∈ range v.length, weight (d+1) (k+j) * item v j 0 := by
  induction v generalizing k with
  | nil => rw [List.length_nil, range_zero, sum_empty]; rfl
  | cons c v ih =>
    change weight (d+1) k * c + forceN (k+1) (dot d v) = _
    rw [forceN_eq, ih, List.length_cons, sum_range_succ', Nat.add_zero, item_zero, add_comm]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [item_succ, show k+1+j = k+(j+1) by omega]

/-- A full identification of the polynomial, including the vanishing
coefficient at the inversion count. -/
theorem recover_H {Y : ℝ[X]} {v h : Coefs} {d : ℕ}
    (hd : Y.natDegree = d) (hh : (H Y).natDegree ≤ d)
    (hv : v.length = d+1) (hc : h.length = d)
    (ha : ∀ m, m ≤ d → A Y d m = ((item v (d-m) 0 : ℤ) : ℝ))
    (hf : Passes (testCoeff v h d) (d+1)) :
    H Y = poly h := by
  ext i
  rw [poly_coeff]
  by_cases hi : i ≤ d
  · have hnum := numerator_high hd.le (m := d-i) (by omega)
    rw [Nat.sub_sub_self hi] at hnum
    have hit : item h i 0 = dot d (v.drop i) 0 := eq_of_beq (hf i (by omega))
    rw [H,hd,hnum,hit,dot_eq,List.length_drop,hv,show d+1-i=d-i+1 by omega,Int.cast_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    rw [Nat.zero_add, weight_eq, Int.cast_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg,
      Int.cast_one, Int.cast_natCast, item_drop, ha _ (by omega), show d-(d-i-j)=i+j by omega]
  rw [coeff_eq_zero_of_natDegree_lt (hh.trans_lt (lt_of_not_ge hi)),
    item_ge h 0 (by omega), Int.cast_zero]

end
end KeyLab.Full
