import KeyLab.Weights

/-!
Extend the identity at all natural k to an identity of real polynomials.
The negative evaluations are then exactly those of the integer evaluator.
-/
namespace KeyLab.Kernel
noncomputable section
open Polynomial

def assemble {M : Type} [AddCommGroup M] (a b c : ℕ) (path : Word) (f : ℕ → M) : M :=
  triple scaled a b c (run f path)

theorem assemble_map {M N : Type} [AddCommGroup M] [AddCommGroup N]
    (φ : M →+ N) (a b c : ℕ) (path : Word) (f : ℕ → M) :
    φ (assemble a b c path f) = assemble a b c path (fun h => φ (f h)) := by
  rw [assemble, assemble, triple_map]
  simp only [run_map]

theorem assemble_eval (a b c : ℕ) (path : Word) (f : ℕ → ℝ[X]) (x : ℝ) :
    (assemble a b c path f).eval x = assemble a b c path (fun h => (f h).eval x) :=
  assemble_map (evalRingHom x).toAddMonoidHom _ _ _ _ _

theorem assemble_cast (a b c : ℕ) (path : Word) (f : ℕ → ℤ) :
    ((assemble a b c path f : ℤ) : ℝ) = assemble a b c path (fun h => (f h : ℝ)) :=
  assemble_map (Int.castRingHom ℝ).toAddMonoidHom _ _ _ _ _

theorem assemble_result (n m a b c : ℕ) (path : Word) :
    assemble a b c path (vandEval n m) = result n m a b c path := by
  have he : (scaled : ℤ → ℤ → ℤ) = (· * ·) := by
    funext z x
    rw [scaled, zsmul_eq_mul, Int.cast_id]
  rw [assemble, he, result]

theorem weightPoly_result (n m a b c : ℕ) (path : Word) :
    (assemble a b c path (weightPoly n)).eval (m : ℝ) = result n m a b c path := by
  rw [← assemble_result, assemble_cast, assemble_eval]
  congr 1
  funext h
  simpa only [Int.cast_natCast, vandEval_offset m h n 0] using weightPoly_eval n h (m : ℤ)

def reflected (n k : ℕ) : Poly →+ ℝ :=
  (Int.castRingHom ℝ).toAddMonoidHom.comp
    ((AddMonoidHom.mulLeft ((-1 : ℤ)^(numPairs n))).comp
    ((W n 0).comp (AddMonoidHom.mulRight (seed n k))))

lemma reflected_apply (n k : ℕ) (f : Poly) :
    reflected n k f = ((-1 : ℤ)^(numPairs n) * W n 0 (f * seed n k) : ℤ) := rfl

theorem reflected_atom {p : ℕ} (hp : 15 ≤ p) (n k h : ℕ) :
    (weightPoly n h).eval (-(k : ℝ)-1) = reflected n k (atom n p h) := by
  have he : -(k : ℝ)-1 = ((-(k : ℤ)-1 : ℤ) : ℝ) := by push_cast; rfl
  rw [he, weightPoly_eval, weight_at_nat hp, reflected_apply]

/-- Polynomial identity, without any sign or positivity assumption on the
coefficients of the transformed shape. -/
theorem continuation {n p a b c : ℕ} {path : Word} {w : Perm} (hw : InRank n w)
    (hp : 15 ≤ p) (he : dual p hw = assemble a b c path (atom n p)) :
    assemble a b c path (weightPoly n) =
      C ((-1 : ℝ)^(numPairs n) * normalizer n) * (specPoly hw).comp (-X-1) := by
  apply eq_of_infinite_eval_eq
  have hinj : Function.Injective (fun k : ℕ => -(k : ℝ)-1) := by
    intro i j h
    dsimp only at h
    exact_mod_cast (by linarith : (i : ℝ) = j)
  apply (Set.infinite_range_of_injective hinj).mono
  rintro x ⟨k,rfl⟩
  simp only [Set.mem_setOf, assemble_eval, reflected_atom hp]
  rw [← assemble_map (reflected n k), ← he, reflected_apply, ← dual_pairing,
    eval_mul, eval_C, eval_comp, eval_sub, eval_neg, eval_X, eval_one,
    show -(-(k : ℝ)-1)-1 = k by ring,
    specPoly_eval hw (expression_reduced hw) (expression_perm hw)]
  push_cast
  ring

/-- Convert an independently checked integer evaluation into a value of
the original specialization polynomial at a negative argument. -/
theorem certified {n p a b c d m : ℕ} {path : Word} {w : Perm} {v : ℤ}
    (hw : InRank n w) (hp : 15 ≤ p)
    (he : dual p hw = assemble a b c path (atom n p))
    (hv : result n m a b c path =
      (vandZero 1 n : ℤ) * ((-1 : ℤ)^(numPairs n+d) * v)) :
    A (specPoly hw) d m = v := by
  have h := weightPoly_result n m a b c path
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
end KeyLab.Kernel
