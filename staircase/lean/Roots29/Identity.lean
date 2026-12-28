import Rank29.Counterexample
import Roots29.LowerBag
import Roots29.UpperBag
import Roots29.LowerValuesAll
import Roots29.UpperValuesAll
import Roots29.LowerCoeffsAll
import Roots29.UpperCoeffsAll

/-!
Identification of both certified coefficient lists with the actual key
numerators. No real-root hypothesis enters this step.
-/
namespace KeyLab.Full
noncomputable section
open Sparse Kernel Example29

set_option maxRecDepth 4096
set_option exponentiation.threshold 4096

theorem lower_packed : packed Lower.b21.all LowerData.a := by
  rw [← eq_of_beq LowerData.sum_ok]
  exact packed_join
    (packed_join (packed_join LowerData.atBase0 LowerData.atBase1)
      (packed_join LowerData.atBase2 LowerData.atBase3))
    (packed_join (packed_join LowerData.atBase4 LowerData.atBase5)
      (packed_join LowerData.atBase6 LowerData.atBase7))

theorem upper_packed : packed Upper.b21.all UpperData.a := by
  rw [← eq_of_beq UpperData.sum_ok]
  exact packed_join (packed_join UpperData.atBase0 UpperData.atBase1)
    (packed_join UpperData.atBase2 UpperData.atBase3)

theorem lower_identity :
    lin (weightPoly 29) Lower.b21.all = poly (original LowerData.a) :=
  full_identity LowerData.mass_ok LowerData.height lower_packed

theorem upper_identity :
    lin (weightPoly 29) Upper.b21.all = poly (original UpperData.a) :=
  full_identity UpperData.mass_ok UpperData.height upper_packed

/-- Evaluating the negated coefficient list keeps the large Horner
intermediates positive in the integer verifier. -/
lemma horner_neg (a : Coefs) (x : ℕ) :
    horner x (a.map Neg.neg) = -horner x a := by
  induction a with
  | nil => change (0 : ℤ) = -0; simp
  | cons c cs ih =>
    rw [List.map_cons,horner_cons,horner_cons,ih]
    ring

theorem negate_values {a v : Coefs} {s : ℤ} {d : ℕ}
    (ok : Passes (testValue (a.map Neg.neg) s v d) (d+1)) :
    Passes (testValue a (-s) v d) (d+1) := by
  intro i hi
  have he : horner i (a.map Neg.neg) = s * item v (d-i) 0 := eq_of_beq (ok i hi)
  rw [horner_neg] at he
  rw [testValue, neg_mul, ← he, neg_neg, beq_self_eq_true]

theorem lower_key : keyH w_rank = poly LowerData.h := by
  apply recover_H w_degree _ LowerData.value_count LowerData.coeff_count _ LowerCoeffs.all
  · change (keyH w_rank).natDegree ≤ 398
    rw [w_numerator_degree]
    decide
  exact recover_A w_rank w_expansion lower_identity (by decide +kernel) LowerValues.all

theorem upper_key : keyH u_rank = poly UpperData.h := by
  apply recover_H u_degree _ UpperData.value_count UpperData.coeff_count _ UpperCoeffs.all
  · change (keyH u_rank).natDegree ≤ 399
    rw [u_numerator_degree]
    decide
  exact recover_A u_rank u_expansion upper_identity (by decide +kernel) (negate_values UpperValues.all)

end
end KeyLab.Full
