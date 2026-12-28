import Above34
import Rank29

namespace KeyLab

theorem Example29.not_interlaces : ¬ Interlaces (keyH w_rank) (keyH u_rank) := by
  rintro (⟨_,hi⟩|⟨he,_⟩)
  · exact Example29.not_interlaces_up hi
  rw [Example29.w_numerator_degree, Example29.u_numerator_degree] at he
  exact (by decide : 397 ≠ 398) he

/-- All larger ranks use the extensions by fixed points proved in Padding. -/
theorem all_ge_29 (n : ℕ) (hn : 29 ≤ n) : FailureAt n :=
  (examples_ge_29 n hn).failure

theorem not_left_interlacing_from_29 : ¬ LeftInterlacing :=
  fun h => Example29.not_interlaces (h 29 _ _ Example29.w_rank Example29.u_rank Example29.cover)

end KeyLab
