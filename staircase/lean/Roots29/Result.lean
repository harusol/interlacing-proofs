import Roots29.Identity
import Roots29.SignsAll
import Roots29.Order

/-!
The exact simultaneous root certificate for the rank-29 example.
Both root multisets are identified explicitly with slots from one strictly
decreasing sequence, and the construction extends to every larger rank.
-/
namespace KeyLab.Full
noncomputable section
open Polynomial Example29

theorem joint : Joint (keyH w_rank) (keyH u_rank) := by
  have hf := w_numerator_degree
  have hg := u_numerator_degree
  rw [lower_key] at hf
  rw [upper_key] at hg
  rw [lower_key,upper_key]
  exact joint_from_tests hf hg LowerData.positive UpperData.positive Signs.all

theorem lower_simple : SimpleNegative (keyH w_rank) := joint.2.2.1

theorem upper_simple : SimpleNegative (keyH u_rank) := joint.2.2.2.1

theorem lower_count : (keyH w_rank).roots.card = 397 :=
  (splits_iff_card_roots.mp lower_simple.1).trans w_numerator_degree

theorem upper_count : (keyH u_rank).roots.card = 398 :=
  (splits_iff_card_roots.mp upper_simple.1).trans u_numerator_degree

theorem joint_order : OuterReversal (keyH w_rank) (keyH u_rank) := joint.2.2.2.2.2

theorem no_common_root : ∀ x ∈ (keyH w_rank).roots, x ∉ (keyH u_rank).roots :=
  joint.2.2.2.2.1

lemma positive_coeff {h : Coefs} (hh : Positive h) {i : ℕ} (hi : i < h.length) :
    0 < (poly h).coeff i := by
  rw [poly_coeff]
  have he : 0 < item h i (0 : ℤ) := by
    induction h generalizing i with
    | nil => simp at hi
    | cons c cs ih =>
      change (decide (0 < c) && cs.all _) = true at hh
      rcases Bool.and_eq_true_iff.mp hh with ⟨hc,ht⟩
      cases i with
      | zero => exact of_decide_eq_true hc
      | succ i => exact ih ht (by simpa using hi)
  exact_mod_cast he

theorem lower_positive (i : ℕ) (hi : i ≤ 397) : 0 < (keyH w_rank).coeff i := by
  rw [lower_key]
  apply positive_coeff LowerData.positive
  rw [LowerData.coeff_count]
  omega

theorem upper_positive (i : ℕ) (hi : i ≤ 398) : 0 < (keyH u_rank).coeff i := by
  rw [upper_key]
  apply positive_coeff UpperData.positive
  rw [UpperData.coeff_count]
  omega

theorem counterexample :
    LeftCover 29 w u ∧ (keyH w_rank).roots.card = 397 ∧ (keyH u_rank).roots.card = 398 ∧
    SimpleNegative (keyH w_rank) ∧ SimpleNegative (keyH u_rank) ∧
    OuterReversal (keyH w_rank) (keyH u_rank) ∧ ¬ InterlacesUp (keyH w_rank) (keyH u_rank) :=
  ⟨cover,lower_count,upper_count,lower_simple,upper_simple,joint_order,not_interlaces_up⟩

/-- For ranks above 29 the extra positions are fixed on the right. -/
theorem at_every_rank (n : ℕ) (hn : 29 ≤ n) :
    ∃ (v z : Perm) (hv : InRank n v) (hz : InRank n z),
      LeftCover n v z ∧ (keyH hv).roots.card = 397 ∧ (keyH hz).roots.card = 398 ∧
      Joint (keyH hv) (keyH hz) ∧ ¬ InterlacesUp (keyH hv) (keyH hz) := by
  refine ⟨w,u,w_rank.weaken hn,u_rank.weaken hn,cover.weaken hn,?_⟩
  rw [keyH_append_fixed w_rank hn,keyH_append_fixed u_rank hn]
  exact ⟨lower_count,upper_count,joint,not_interlaces_up⟩

end
end KeyLab.Full
