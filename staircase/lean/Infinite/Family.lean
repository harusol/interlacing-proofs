import Rank29.Example
import Padding

/-!
Keep the same permutation in the complement, followed by the decreasing
tail. Equivalently shift all old values up by n-29 and append a decreasing
list of the new smallest values. This differs from appending fixed points.
-/
namespace KeyLab.Unbounded
noncomputable section
open Kernel Sparse Finset

def lift29 (n : ℕ) (z : Perm) : Perm := z.trans ((rev 29).trans (rev n))
def w (n : ℕ) := lift29 n Example29.w
def g (n : ℕ) := lift29 n Example29.u

lemma lifted_rank {n : ℕ} (hn : 29 ≤ n) {z : Perm} (hz : InRank 29 z) :
    InRank n (lift29 n z) := by
  intro x hx
  have h := hn.trans hx
  rw [lift29,Equiv.trans_apply,Equiv.trans_apply,hz _ h,rev_rank _ _ h,rev_rank _ _ hx]

lemma lift_first {n i : ℕ} (hn : 29 ≤ n) {z : Perm} (hz : InRank 29 z) (hi : i < 29) :
    lift29 n z i = n-29+z i := by
  have := hz.lt hi
  rw [lift29,Equiv.trans_apply,Equiv.trans_apply,rev_lt this,rev_lt (by omega)]
  omega

lemma lift_last {n i : ℕ} {z : Perm} (hz : InRank 29 z) (hi : 29 ≤ i) (hx : i < n) :
    lift29 n z i = n-1-i := by
  rw [lift29,Equiv.trans_apply,Equiv.trans_apply,hz i hi,rev_rank _ _ hi,rev_lt hx]

theorem w_rank {n : ℕ} (hn : 29 ≤ n) : InRank n (w n) := lifted_rank hn Example29.w_rank
theorem g_rank {n : ℕ} (hn : 29 ≤ n) : InRank n (g n) := lifted_rank hn Example29.u_rank

lemma rev_twice (n i : ℕ) : rev n (rev n i) = i := (rev n).symm_apply_apply i

lemma lift_complement (n : ℕ) (z : Perm) :
    lift29 n (z.trans (rev 29)) = z.trans (rev n) := by
  ext i
  simp only [lift29,Equiv.trans_apply,rev_twice]

theorem w_complement (n : ℕ) : w n = (perm Example29.a).trans (rev n) := by
  rw [w,Example29.w,lift_complement]

lemma lift_reversed (n : ℕ) (z : Perm) :
    lift29 n z = (z.trans (rev 29)).trans (rev n) := by
  ext i
  rfl

theorem g_complement (n : ℕ) :
    g n = (Example29.u.trans (rev 29)).trans (rev n) := lift_reversed _ _

theorem swap {n : ℕ} (hn : 29 ≤ n) : g n = left (n-11) (w n) := by
  ext x
  rw [left_apply]
  by_cases hx : x < 29
  · rw [w,g,lift_first hn Example29.w_rank hx,lift_first hn Example29.u_rank hx,
      Example29.u,left_apply,show n-11=n-29+18 by omega]
    exact (congrFun (s_shift (n-29) 18) (Example29.w x)).symm
  by_cases he : x < n
  · rw [w,g,lift_last Example29.w_rank (by omega) he,lift_last Example29.u_rank (by omega) he,
      s_out (by omega) (by omega)]
  rw [w_rank hn _ (by omega),g_rank hn _ (by omega),s_out (by omega) (by omega)]

theorem ascent {n : ℕ} (hn : 29 ≤ n) : Ascent (n-11) (w n) := by
  have a : (w n).symm (n-11) = 7 := by
    apply (w n).symm_apply_eq.mpr
    rw [w,lift_first hn Example29.w_rank (by decide),show Example29.w 7 = 18 by decide +kernel]
    omega
  have b : (w n).symm (n-11+1) = 9 := by
    apply (w n).symm_apply_eq.mpr
    rw [w,lift_first hn Example29.w_rank (by decide),show Example29.w 9 = 19 by decide +kernel]
    omega
  rw [Ascent,a,b]
  decide

theorem cover {n : ℕ} (hn : 29 ≤ n) : LeftCover n (w n) (g n) :=
  ⟨w_rank hn,n-11,by omega,ascent hn,swap hn⟩

/-- No nonempty proper initial segment is preserved. -/
def Indecomposable (n : ℕ) (z : Perm) : Prop :=
  ∀ r : ℕ, 0 < r → r < n → ∃ i, i < r ∧ r ≤ z i

lemma first_largest {n : ℕ} (hn : 29 ≤ n) :
    w n 0 = n-1 ∧ g n 0 = n-1 := by
  rw [w,g,lift_first hn Example29.w_rank (by decide),lift_first hn Example29.u_rank (by decide),
    show Example29.w 0 = 28 by decide +kernel, show Example29.u 0 = 28 by decide +kernel]
  omega

theorem indecomposable {n : ℕ} (hn : 29 ≤ n) :
    Indecomposable n (w n) ∧ Indecomposable n (g n) := by
  obtain ⟨h₁,h₂⟩ := first_largest hn
  constructor <;> intro r hr hr' <;> exact ⟨0,hr,by omega⟩

theorem pairs_eq (n : ℕ) : numPairs n = (n*n-n)/2 := by
  have h : 2 * numPairs n + n = n*n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [show numPairs (n+1) = n + numPairs n from rfl]
      nlinarith
  omega

theorem w_length {n : ℕ} (hn : 29 ≤ n) : invCount n (w n) + 8 = numPairs n := by
  have hv := Example29.valid_a.mono hn
  have h := rev_count hv.inRank
  rw [(reduced_iff hv).mp Example29.reduced_a,← pairs_eq] at h
  rw [w_complement]
  exact h

theorem g_length {n : ℕ} (hn : 29 ≤ n) : invCount n (g n) = invCount n (w n) + 1 :=
  (cover hn).count

theorem degree_large {n : ℕ} (hn : 29 ≤ n) : 3 ≤ invCount n (w n) := by
  have h : 406 ≤ numPairs n := by
    induction n, hn using Nat.le_induction with
    | base => decide +kernel
    | succ n hn ih =>
      rw [show numPairs (n+1) = n + numPairs n from rfl]
      omega
  have := w_length hn
  omega

end
end KeyLab.Unbounded
