import FiniteKey.Operators
import FiniteKey.Roots

/-! Complete equivalence of the universal statements in the two models. -/
namespace Staircase
noncomputable section
variable {n : ℕ} {w g : KeyLab.Perm}

lemma step_restrict (hw : KeyLab.InRank n w) (hg : KeyLab.InRank n g) :
    LeftStep (restrict hw) (restrict hg) ↔ KeyLab.LeftCover n w g := by
  rw [leftStep_iff,extend_restrict,extend_restrict]

lemma inv_restrict (hw : KeyLab.InRank n w) :
    inversions (restrict hw) = KeyLab.invCount n w := by
  rw [inversions_eq,extend_restrict]

lemma indecomp_restrict (hw : KeyLab.InRank n w) :
    Indecomposable (restrict hw) ↔ ∀ r, 0 < r → r < n → ∃ i, i < r ∧ r ≤ w i := by
  rw [indecomposable_iff,extend_restrict]

theorem claim_iff : LeftInterlacing ↔ KeyLab.LeftInterlacing := by
  constructor
  · intro h n w g hw hg hc
    exact (interlaces_iff _ _).mp (h n (restrict hw) (restrict hg) _ _
      ((step_restrict hw hg).mpr hc) ((numerator_restrict hw _).mpr rfl)
      ((numerator_restrict hg _).mpr rfl))
  intro h n w g f q hc hf hq
  rw [(numerator_iff w _).mp hf,(numerator_iff g _).mp hq,interlaces_iff]
  exact h n _ _ (extend_rank w) (extend_rank g) ((leftStep_iff w g).mp hc)

/-- A small additional witness requiring only the older rank-34 calculation. -/
theorem rank34 :
    ∃ (v z : Equiv.Perm (Fin 34)) (f h : Polynomial ℝ),
      LeftStep v z ∧ inversions v = 553 ∧ inversions z = 554 ∧
      Numerator v f ∧ Numerator z h ∧ f.natDegree = 552 ∧ h.natDegree = 553 ∧
      ¬ Interlaces f h := by
  have hx := KeyLab.Example34.w_rank
  have hy := KeyLab.Example34.u_rank
  exact ⟨restrict hx,restrict hy,KeyLab.keyH hx,KeyLab.keyH hy,
    (step_restrict hx hy).mpr KeyLab.Example34.cover,
    (inv_restrict hx).trans KeyLab.Example34.w_length,
    (inv_restrict hy).trans KeyLab.Example34.u_length,
    (numerator_restrict hx _).mpr rfl,(numerator_restrict hy _).mpr rfl,
    KeyLab.Example34.w_numerator_degree,KeyLab.Example34.u_numerator_degree,
    fun h => KeyLab.Example34.not_interlaces ((interlaces_iff _ _).mp h)⟩

end
end Staircase
