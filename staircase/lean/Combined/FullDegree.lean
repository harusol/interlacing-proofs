import Roots29.Result

/-!
An alternative path from the full integer coefficient certificates to
the joint order of the roots. The initial degree bound follows from
truncation, and the exact degrees follow from the last list entries.
No separate top-three-coefficient or moment test is needed here.
-/
namespace Staircase.FromList
noncomputable section
open Polynomial KeyLab KeyLab.Full KeyLab.Example29

set_option maxRecDepth 4096

theorem bound {Y : ℝ[X]} {d : ℕ} (he : Y.natDegree = d) : (H Y).natDegree ≤ d := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro i hi
  rw [H,numerator,he,PowerSeries.coeff_trunc,if_neg (by omega)]

theorem degree {a : Coefs} {d : ℕ} (h : Positive a) (he : a.length = d+1) :
    (poly a).natDegree = d := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    rw [poly_coeff,item_ge a 0 (by omega),Int.cast_zero]
  exact (positive_coeff h (show d < a.length by omega)).ne'

theorem lower : keyH w_rank = poly LowerData.h := by
  apply recover_H w_degree (bound w_degree) LowerData.value_count LowerData.coeff_count _
    LowerCoeffs.all
  exact recover_A w_rank w_expansion lower_identity (by decide +kernel) LowerValues.all

theorem upper : keyH u_rank = poly UpperData.h := by
  apply recover_H u_degree (bound u_degree) UpperData.value_count UpperData.coeff_count _
    UpperCoeffs.all
  exact recover_A u_rank u_expansion upper_identity (by decide +kernel) (negate_values UpperValues.all)

theorem root_data {n : ℕ} (hn : 29 ≤ n) :
    let f := keyH (w_rank.weaken hn)
    let g := keyH (u_rank.weaken hn)
    (∀ i, i ≤ 397 → 0 < f.coeff i) ∧ (∀ i, i ≤ 398 → 0 < g.coeff i) ∧ Joint f g := by
  dsimp only
  rw [keyH_append_fixed w_rank hn,keyH_append_fixed u_rank hn,FromList.lower,FromList.upper]
  refine ⟨fun i hi => positive_coeff LowerData.positive ?_,
    fun i hi => positive_coeff UpperData.positive ?_,?_⟩
  · rw [LowerData.coeff_count]
    omega
  · rw [UpperData.coeff_count]
    omega
  exact joint_from_tests (FromList.degree LowerData.positive LowerData.coeff_count)
    (FromList.degree UpperData.positive UpperData.coeff_count) LowerData.positive UpperData.positive Signs.all

end
end Staircase.FromList
