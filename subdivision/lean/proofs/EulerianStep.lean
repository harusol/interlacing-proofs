import EulerianNodes

noncomputable section
namespace Spline.Eulerian
open Knots Multiset
variable {R : Type*} [Field R] [LinearOrder R]

/-- A Heaviside jet multiplied by the linear factors at l+1,...,l+n. -/
def jet (g : ℤ → R) (c : R) (l : ℤ) : ℕ → R → ℕ → R
  | 0 => fun x k => if c ≤ x ∧ k = 0 then 1 else 0
  | n+1 => factor (g (l+n+1)) (jet g c l n)

theorem jet_high (g : ℤ → R) (c : R) (l : ℤ) (n k : ℕ) (x : R) (h : n < k) :
    jet g c l n x k = 0 := by
  induction n generalizing k with
  | zero => simp [jet, h.ne']
  | succ n ih =>
    rw [jet, factor, ih k (by omega), if_neg (by omega), ih _ (by omega), mul_zero, add_zero]

omit [Field R] [LinearOrder R] in
theorem pure_window {g : ℤ → R} (i : ℤ) (m : ℕ) (h : ∀ t, i ≤ t → t < i+m → g t = g i) :
    window g i m = replicate m (g i) := by
  induction m generalizing i with
  | zero => rfl
  | succ m ih =>
    rw [window, replicate_succ]
    cases m with
    | zero => rfl
    | succ m =>
      have e := h (i+1) (by omega) (by omega)
      rw [ih _ (fun t ht hu => (h _ (by omega) (by omega)).trans e.symm), e]

theorem flat_zero (g : ℤ → R) (hg : Monotone g) (c : R) (l i : ℤ) (n : ℕ)
    (he : g (i+n+1) = g i) : diff (jet g c l n) (window g i (n+2)) = 0 := by
  rw [pure_window _ _ (fun t ht hu => le_antisymm ((hg (show t ≤ i+n+1 by omega)).trans he.le)
      (hg ht)), replicate_succ, pure_cons _ _ _ (by
        intro x hx; exact (mem_replicate.mp hx).2), card_replicate]
  exact jet_high _ _ _ _ _ _ (by omega)

#print axioms flat_zero
end Spline.Eulerian
