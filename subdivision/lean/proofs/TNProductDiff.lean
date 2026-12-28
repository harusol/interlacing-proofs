import SplineInsertion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

noncomputable section
namespace Spline.Grid
open Finset
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

def term (f : ℕ → R) (s : Finset ℕ) (i : ℕ) : R :=
  f i / ∏ j ∈ s.erase i, ((i : R) - j)

def dd (f : ℕ → R) (s : Finset ℕ) : R := ∑ i ∈ s, term f s i

theorem dd_erase (f : ℕ → R) (s : Finset ℕ) (a : ℕ) (ha : a ∈ s) :
    dd f (s.erase a) = ∑ i ∈ s, ((i : R) - a) * term f s i := by
  rw [← add_sum_erase s _ ha, sub_self, zero_mul, zero_add, dd]
  apply sum_congr rfl
  intro i hi
  have h := (mem_erase.mp hi).1
  have hn : (i : R) - a ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h)
  unfold term
  rw [erase_right_comm, ← mul_prod_erase (s.erase i) (fun j => (i : R) - j)
    (mem_erase.mpr ⟨h.symm, ha⟩)]
  simp only [div_mul_eq_div_div, mul_div_assoc', mul_div_cancel₀ _ hn]

theorem dd_diff (f : ℕ → R) (s : Finset ℕ) {a b : ℕ} (ha : a ∈ s) (hb : b ∈ s) :
    ((b : R) - a) * dd f s = dd f (s.erase a) - dd f (s.erase b) := by
  rw [dd_erase f s a ha, dd_erase f s b hb, dd, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  ring

theorem dd_mix (f : ℕ → R) (s : Finset ℕ) {a b p : ℕ}
    (ha : a ∈ s) (hb : b ∈ s) (hp : p ∈ s) (hab : a < b) :
    dd f (s.erase p) = ((p : R) - a) / (b - a : R) * dd f (s.erase b) +
      ((b : R) - p) / (b - a : R) * dd f (s.erase a) := by
  have hn : (b : R) - a ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hab.ne')
  rw [dd_erase f s p hp, dd_erase f s b hb, dd_erase f s a ha,
      mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  field_simp
  ring

#print axioms dd_mix
end Spline.Grid
