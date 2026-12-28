import Padding
import KeyLab.Counterexample

namespace KeyLab

/-- With the direction and equal-degree convention of the question. -/
def FailureAt (n : ℕ) : Prop :=
  ∃ (w u : Perm) (hw : InRank n w) (hu : InRank n u),
    LeftCover n w u ∧ ¬ Interlaces (keyH hw) (keyH hu)

theorem CounterAt.failure {n d : ℕ} (h : CounterAt n d) : FailureAt n := by
  obtain ⟨w,u,hw,hu,hc,_,_,h₁,h₂,h₃⟩ := h
  refine ⟨w,u,hw,hu,hc,?_⟩
  rintro (⟨_,hi⟩|⟨hd,_⟩)
  · exact h₃ hi
  omega

theorem Example34.at_rank : CounterAt 34 553 := by
  refine ⟨Example34.w,Example34.u,Example34.w_rank,Example34.u_rank,
    Example34.cover,Example34.w_length,Example34.u_length,?_,
    Example34.u_numerator_degree,Example34.not_interlaces_up⟩
  rw [Example34.w_numerator_degree]

theorem all_ge_34 (n : ℕ) (hn : 34 ≤ n) : FailureAt n :=
  (Example34.at_rank.weaken hn).failure

end KeyLab
