import Infinite.Codes
import Infinite.Traces

/-! The two complement expansions are valid uniformly in the rank. -/
namespace KeyLab.Unbounded
noncomputable section
open Kernel Sparse

lemma shorten {n : ℕ} (hn : 29 ≤ n) {b : Word} (hb : Valid 3 b) (x y z : ℕ) :
    Tact (longWord 7) (act b (shape n n (three x y z))) =
      Tact short (act b (shape n n (three x y z))) := by
  rw [Tact_unique long_reduced short_tail_reduced long_perm, Tact_append]
  have hf : ∀ i ∈ tail, σ i (act b (shape n n (three x y z))) =
      act b (shape n n (three x y z)) := by
    intro i hi
    obtain ⟨h₁,h₂⟩ := tail_range i hi
    refine tail_swap hb h₁ (shape_swap (h₂.trans_le hn) ?_ _)
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h₁
    rw [Nat.add_comm 3 j]
    rfl
  rw [Tact_fixed tail hf]

lemma expand_at_rank {n p x y z : ℕ} {b : Word} (hn : 3 ≤ n)
    (hp : 15 ≤ p) (hx : x < 16) (hy : y < 16) (hz : z < 16) (hb : Valid 3 b) :
    act b (shape n p (three x y z)) = assemble x y z b.reverse (atom n p) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  exact expand_word (hb.mono (show 3 ≤ 3+k by omega)) hp hx hy hz

theorem uniform {n : ℕ} (hn : 29 ≤ n) {v : Perm} (hv : InRank 29 v)
    {x y z : ℕ} {b : Word} {t : Tape} (hx : x < 16) (hy : y ≤ x) (hz : z ≤ y)
    (hb : Valid 3 b) (hd : Down v (longWord 7 ++ b))
    (hc : ∀ j, j < 29 → code 29 (follow v (longWord 7 ++ b)) j = raised (three x y z) 7 j)
    (ht : Tact short (assemble x y z b.reverse (atom n n)) = lin (atom n n) t) :
    dual (n+7) (lifted_rank hn hv) = lin (atom n (n+7)) t := by
  have he := expand_at_rank (n := n) (p := n) (y := y) (z := z)
    (by omega) (by omega) hx (by omega) (by omega) hb
  have hr := row_recursion (three_le (by omega : x ≤ n) hy hz) hb 7 (by omega : 7+3 ≤ n)
  rw [dual_checked (lifted_rank hn hv) (by omega) (lift_down hn hv hd)
    (lift_checked hn hv hd hc) (raised_down (three_down hy hz) 7),hr,shorten hn hb,
    he,ht,det_lin (by omega : 15 ≤ n)]

theorem w_expansion {n : ℕ} (hn : 29 ≤ n) :
    dual (n+7) (w_rank hn) = lin (atom n (n+7)) Sparse.Lower.b21.all :=
  uniform hn Example29.w_rank (by decide : 3 < 16) (by decide : 3 ≤ 3) (by decide : 2 ≤ 3)
    (valid_nil 3) Example29.w_down Example29.w_code (Sparse.Lower.trace_uniform hn)

theorem g_expansion {n : ℕ} (hn : 29 ≤ n) :
    dual (n+7) (g_rank hn) = lin (atom n (n+7)) Sparse.Upper.b21.all :=
  uniform hn Example29.u_rank (by decide : 4 < 16) (by decide : 2 ≤ 4) (by decide : 2 ≤ 2)
    (by simp [Valid] : Valid 3 [0]) Example29.u_down Example29.u_code (Sparse.Upper.trace_uniform hn)

end
end KeyLab.Unbounded
