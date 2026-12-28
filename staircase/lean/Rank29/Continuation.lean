import Rank29.FastProof

/-!
Polynomial continuation for an arbitrary proved linear combination of packed
monomials. This interface allows sparse sums with no assumed support shape.
-/
namespace KeyLab.Sparse
noncomputable section
open Kernel Polynomial

theorem lin_eval (f : ℕ → ℝ[X]) (x : ℝ) (t : Tape) :
    (lin f t).eval x = lin (fun h => (f h).eval x) t :=
  lin_map (evalRingHom x).toAddMonoidHom _ _

theorem lin_cast (f : ℕ → ℤ) (t : Tape) :
    ((lin f t : ℤ) : ℝ) = lin (fun h => (f h : ℝ)) t :=
  lin_map (Int.castRingHom ℝ).toAddMonoidHom _ _

theorem weight_eval (n m : ℕ) (t : Tape) :
    (lin (weightPoly n) t).eval (m : ℝ) = exactSample t n m := by
  rw [sample_fast, ← sample_eq, lin_cast, lin_eval]
  congr 1
  funext h
  simpa only [Int.cast_natCast, vandEval_offset m h n 0] using weightPoly_eval n h (m : ℤ)

theorem continuation {n p : ℕ} {t : Tape} {w : Perm} (hw : InRank n w)
    (hp : 15 ≤ p) (he : dual p hw = lin (atom n p) t) :
    lin (weightPoly n) t =
      C ((-1 : ℝ)^(numPairs n) * normalizer n) * (specPoly hw).comp (-X-1) := by
  apply eq_of_infinite_eval_eq
  have hinj : Function.Injective (fun k : ℕ => -(k : ℝ)-1) := by
    intro i j h
    dsimp only at h
    exact_mod_cast (by linarith : (i : ℝ) = j)
  apply (Set.infinite_range_of_injective hinj).mono
  rintro x ⟨k,rfl⟩
  simp only [Set.mem_setOf, lin_eval, reflected_atom hp]
  rw [← lin_map (reflected n k), ← he, reflected_apply, ← dual_pairing,
    eval_mul, eval_C, eval_comp, eval_sub, eval_neg, eval_X, eval_one,
    show -(-(k : ℝ)-1)-1 = k by ring,
    specPoly_eval hw (expression_reduced hw) (expression_perm hw)]
  push_cast
  ring

theorem certified {n p d m : ℕ} {t : Tape} {w : Perm} {v : ℤ} (hw : InRank n w)
    (hp : 15 ≤ p) (he : dual p hw = lin (atom n p) t)
    (hv : exactSample t n m = (vandZero 1 n : ℤ) * ((-1 : ℤ)^(numPairs n+d) * v)) :
    A (specPoly hw) d m = v := by
  have h := weight_eval n m t
  rw [continuation hw hp he, eval_mul, eval_C, eval_comp, eval_sub, eval_neg, eval_X,
    eval_one, hv, vandZero_one] at h
  push_cast at h
  have hh : (-1 : ℝ)^(numPairs n) * (normalizer n : ℝ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (by
      exact_mod_cast (normalizer_pos n).ne')
  have hu : (specPoly hw).eval (-(m : ℝ)-1) = (-1 : ℝ)^d * v := by
    apply mul_left_cancel₀ hh
    rw [h, pow_add]
    ring
  rw [A, hu, ← mul_assoc, ← mul_pow]
  simp

end
end KeyLab.Sparse
