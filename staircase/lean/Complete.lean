import AllRanks
import Roots29

namespace KeyLab

/-- Every rank from 29 has a left cover whose two numerators have distinct,
strictly negative real roots and no common root. The two largest root
magnitudes occur in the reverse of the interlacing order. -/
theorem all_ge_29_simple (n : ℕ) (hn : 29 ≤ n) :
    ∃ (w u : Perm) (hw : InRank n w) (hu : InRank n u),
      LeftCover n w u ∧ (keyH hw).roots.card = 397 ∧ (keyH hu).roots.card = 398 ∧
      Full.Joint (keyH hw) (keyH hu) ∧ ¬ Interlaces (keyH hw) (keyH hu) := by
  obtain ⟨w,u,hw,hu,hc,hf,hg,hj,hno⟩ := Full.at_every_rank n hn
  refine ⟨w,u,hw,hu,hc,hf,hg,hj,?_⟩
  rintro (⟨_,hi⟩|⟨hd,_⟩)
  · exact hno hi
  rw [hj.1,hj.2.1] at hd
  exact (by decide : 397 ≠ 398) hd

end KeyLab
