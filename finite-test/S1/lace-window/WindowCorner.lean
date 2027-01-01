import SplineTN
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Ring

/-! A negative determinant with nonnegative cofactors *before signs* cannot
send a nonzero weakly alternating vector into the same alternating orthant.
This forces a strictly nonzero corner of the adjugate. -/

noncomputable section
namespace LaceWindow
open Matrix
variable {n : ℕ}

def Alt (z : Fin n → ℚ) : Prop := ∀ k, 0 ≤ (-1 : ℚ)^k.val * z k

def GoodFaces (B : Matrix (Fin (n+1)) (Fin (n+1)) ℚ) : Prop :=
  ∀ i k : Fin (n+1), 0 ≤ (B.submatrix i.succAbove k.succAbove).det

theorem sign_sq (k : ℕ) : (-1 : ℚ)^k * (-1 : ℚ)^k = 1 := by
  rw [← mul_pow]
  simp

theorem no_alt {B : Matrix (Fin (n+1)) (Fin (n+1)) ℚ}
    (hB : B.det < 0) (hf : GoodFaces B) {z : Fin (n+1) → ℚ}
    (hz : Alt z) (hw : Alt (B *ᵥ z)) : z = 0 := by
  funext k
  have hp : 0 ≤ (-1 : ℚ)^k.val * (B.adjugate *ᵥ B *ᵥ z) k := by
    change 0 ≤ (-1 : ℚ)^k.val * ∑ i, B.adjugate k i * (B *ᵥ z) i
    rw [Finset.mul_sum]
    refine Finset.sum_nonneg fun i _ => ?_
    rw [adjugate_fin_succ_eq_det_submatrix, pow_add]
    have eq (a b : ℚ) :
        (-1 : ℚ)^k.val * (( (-1 : ℚ)^i.val * (-1 : ℚ)^k.val * a) * b) =
          a * ((-1 : ℚ)^i.val * b) := by
      calc
        _ = ((-1 : ℚ)^k.val * (-1 : ℚ)^k.val) * a * ((-1 : ℚ)^i.val * b) := by ring
        _ = _ := by rw [sign_sq, one_mul]
    rw [eq]
    exact mul_nonneg (hf i k) (hw i)
  rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul,
    mul_left_comm] at hp
  have h := (hz k).eq_or_lt
  rcases h with h | h
  · exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  · exact False.elim ((mul_neg_of_neg_of_pos hB h).not_ge hp)

def normal (V : Matrix (Fin n) (Fin (n+1)) ℚ) (k : Fin (n+1)) : ℚ :=
  (-1 : ℚ)^k.val * (V.submatrix id k.succAbove).det

theorem alt_normal {V : Matrix (Fin n) (Fin (n+1)) ℚ}
    (h : ∀ k : Fin (n+1), 0 ≤ (V.submatrix id k.succAbove).det) : Alt (normal V) := by
  intro k
  rw [normal, ← mul_assoc, sign_sq, one_mul]
  exact h k

theorem dot_normal (B : Matrix (Fin (n+1)) (Fin (n+1)) ℚ) (i : Fin (n+1)) :
    (-1 : ℚ)^i.val * (B i ⬝ᵥ normal (B.submatrix i.succAbove id)) = B.det := by
  rw [det_succ_row B i]
  simp only [dotProduct, normal, submatrix_submatrix, Function.comp_id, Function.id_comp,
    Finset.mul_sum, pow_add]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem normal_zero (V : Matrix (Fin n) (Fin (n+1)) ℚ) (i : Fin n) :
    V i ⬝ᵥ normal V = 0 := by
  let B : Matrix (Fin (n+1)) (Fin (n+1)) ℚ :=
    of (Fin.cons (α := fun _ => Fin (n+1) → ℚ) (V i) (fun j => V j))
  have h : B.submatrix (0 : Fin (n+1)).succAbove id = V := by
    ext a b
    simp [B]
  have e : B 0 = V i := by funext a; simp [B]
  have d := dot_normal B 0
  rw [h, e, det_zero_of_row_eq (M := B) (Fin.succ_ne_zero i) (by funext a; simp [B])] at d
  simpa using d

theorem corner {B : Matrix (Fin (n+2)) (Fin (n+2)) ℚ}
    (hB : B.det < 0) (hf : GoodFaces B)
    (hh : ∀ r c : Fin n → Fin (n+2), StrictMono r → StrictMono c →
        0 ≤ (B.submatrix r c).det) :
    B.adjugate (Fin.last (n+1)) 0 ≠ 0 := by
  intro he
  let l := Fin.last (n+1)
  have ha : ∃ i, B.adjugate l i ≠ 0 := by
    by_contra! h
    have e := congrArg (fun M : Matrix (Fin (n+2)) (Fin (n+2)) ℚ => M l l) (adjugate_mul B)
    simp [Matrix.mul_apply, h] at e
    exact hB.ne e.symm
  obtain ⟨i, hi⟩ := ha
  obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq (y := 0) (show i ≠ 0 by
    intro e; subst i; exact hi he)
  rw [Fin.succAbove_zero] at hi
  let T := B.submatrix Fin.succ (Fin.castSucc : Fin (n+1) → _)
  let U := B.submatrix j.succ.succAbove (Fin.castSucc : Fin (n+1) → _)
  let V := T.submatrix j.succAbove id
  have heT : T.det = 0 := by
    rw [adjugate_fin_succ_eq_det_submatrix, Fin.succAbove_zero, Fin.succAbove_last] at he
    exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  have hiU : U.det ≠ 0 := by
    rw [adjugate_fin_succ_eq_det_submatrix, show l = Fin.last (n+1) from rfl,
      Fin.succAbove_last] at hi
    exact right_ne_zero_of_mul hi
  have hv : U.submatrix (0 : Fin (n+1)).succAbove id = V := by
    ext a b
    simp [V, U, T]
  let z := Fin.snoc (α := fun _ => ℚ) (normal V) 0
  have hz : Alt z := by
    have hv' : Alt (normal V) := by
      apply alt_normal
      intro k
      exact hh (Fin.succ ∘ j.succAbove) (Fin.castSucc ∘ k.succAbove)
        (Fin.strictMono_succ.comp (Fin.strictMono_succAbove j))
        (Fin.strictMono_castSucc.comp (Fin.strictMono_succAbove k))
    intro k
    refine Fin.lastCases ?_ (fun t => ?_) k
    · simp [z]
    · simpa [z] using hv' t
  have hd (k : Fin (n+2)) :
      (B *ᵥ z) k = (fun a : Fin (n+1) => B k a.castSucc) ⬝ᵥ normal V := by
    simp only [mulVec, dotProduct, Fin.sum_univ_castSucc (n := n+1), z,
      Fin.snoc_castSucc, Fin.snoc_last, mul_zero, add_zero]
  have h0 : (B *ᵥ z) 0 = U.det := by
    rw [hd]
    have h := dot_normal U 0
    rw [hv] at h
    simpa [U] using h
  have hw : Alt (B *ᵥ z) := by
    intro k
    refine Fin.cases ?_ (fun t => ?_) k
    · rw [h0]
      simpa [U] using hf j.succ (Fin.last (n+1))
    rw [hd]
    change 0 ≤ _ * (T t ⬝ᵥ normal V)
    by_cases h : t = j
    · subst t
      have d := dot_normal T j
      rw [heT] at d
      rw [(mul_eq_zero.mp d).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))]
      simp
    obtain ⟨u, rfl⟩ := Fin.exists_succAbove_eq h
    change 0 ≤ _ * (V u ⬝ᵥ normal V)
    rw [normal_zero, mul_zero]
  rw [no_alt hB hf hz hw, mulVec_zero] at h0
  exact hiU h0.symm

#print axioms corner
end LaceWindow
