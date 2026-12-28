import KeyLab.Continuation
import KeyLab.Lower1
import KeyLab.Lower2
import KeyLab.Lower3
import KeyLab.Upper1
import KeyLab.Upper2
import KeyLab.Upper3

/-!
The rank-34 left weak order counterexample. Every link from the isobaric
divided difference and the generating series to the integer obstruction is
proved in Lean. Only the six small collections of subtotal lemmas need
nontrivial kernel computation.
-/
namespace KeyLab
noncomputable section
open Polynomial

/-- Equal-degree case, with the first root of f on the left. -/
def InterlacesSame (f g : ℝ[X]) : Prop :=
  f.Splits ∧ g.Splits ∧ (f.roots = 0 ∧ g.roots = 0 ∨
    ∃ (x y : ℝ) (u v : List ℝ), x ≤ y ∧
      ((x::u : List ℝ) : Multiset ℝ) = f.roots ∧
      ((y::v : List ℝ) : Multiset ℝ) = g.roots ∧ Sandwich u y v)

/-- Directed interlacing, with weak inequalities and multiplicity. -/
def Interlaces (f g : ℝ[X]) : Prop :=
  (f.natDegree+1 = g.natDegree ∧ InterlacesUp f g) ∨
  (f.natDegree = g.natDegree ∧ InterlacesSame f g)

/-- The universal claim about staircase key numerators at left weak covers. -/
def LeftInterlacing : Prop :=
  ∀ (n : ℕ) (w u : Perm) (hw : InRank n w) (hu : InRank n u),
    LeftCover n w u → Interlaces (keyH hw) (keyH hu)

namespace Example34
open Kernel

theorem w_expansion :
    dual 33 w_rank = assemble 7 7 6 [2,1,0,3,2,1,4,3,2,5,4,3] (atom 34 33) := by
  rw [w_dual]
  exact expand_word (n := 31) (p := 33) (a := 7) (b := 7) (c := 6)
    (w := pathW) (by simp [Valid, pathW]) (by decide) (by decide) (by decide) (by decide)

theorem u_expansion :
    dual 33 u_rank = assemble 8 6 6 [2,1,0,3,2,1,4,3,2,5,4,3,4] (atom 34 33) := by
  rw [u_dual]
  exact expand_word (n := 31) (p := 33) (a := 8) (b := 6) (c := 6)
    (w := pathU) (by simp [Valid, pathU, pathW]) (by decide) (by decide) (by decide) (by decide)

theorem w_certificate : Values (specPoly w_rank) 553 lower := by
  refine ⟨specPoly_neg_one _ (by rw [w_length]; decide), by decide +kernel, ?_, ?_, ?_⟩
  · apply certified w_rank (by decide : 15 ≤ 33) w_expansion
    rw [Lower1.checked]
    decide +kernel
  · apply certified w_rank (by decide : 15 ≤ 33) w_expansion
    rw [Lower2.checked]
    decide +kernel
  · apply certified w_rank (by decide : 15 ≤ 33) w_expansion
    rw [Lower3.checked]
    decide +kernel

theorem u_certificate : Values (specPoly u_rank) 554 upper := by
  refine ⟨specPoly_neg_one _ (by rw [u_length]; decide), by decide +kernel, ?_, ?_, ?_⟩
  · apply certified u_rank (by decide : 15 ≤ 33) u_expansion
    rw [Upper1.checked]
    decide +kernel
  · apply certified u_rank (by decide : 15 ≤ 33) u_expansion
    rw [Upper2.checked]
    decide +kernel
  · apply certified u_rank (by decide : 15 ≤ 33) u_expansion
    rw [Upper3.checked]
    decide +kernel

theorem w_degree : (specPoly w_rank).natDegree = 553 := (specPoly_degree w_rank).trans w_length
theorem u_degree : (specPoly u_rank).natDegree = 554 := (specPoly_degree u_rank).trans u_length

theorem w_top : Top 553 (keyH w_rank) lower := by
  rw [keyH, H, w_degree]
  exact top_of_values (by decide) w_degree.le w_certificate

theorem u_top : Top 554 (keyH u_rank) upper := by
  rw [keyH, H, u_degree]
  exact top_of_values (by decide) u_degree.le u_certificate

theorem w_numerator_degree : (keyH w_rank).natDegree = 552 := w_top.1
theorem u_numerator_degree : (keyH u_rank).natDegree = 553 := u_top.1

theorem not_interlaces_up : ¬ InterlacesUp (keyH w_rank) (keyH u_rank) :=
  not_interlaces_of_gap (by decide : 3 ≤ 553) w_top u_top gap_pos

theorem not_interlaces : ¬ Interlaces (keyH w_rank) (keyH u_rank) := by
  rintro (⟨_,h⟩|⟨h,_⟩)
  · exact not_interlaces_up h
  rw [w_numerator_degree, u_numerator_degree] at h
  exact (by decide : 552 ≠ 553) h

/-- Permutations w and u are printed in one-based notation in Example34.lean.
The actual swap exchanges values 27 and 28 at positions 5 and 7. -/
theorem counterexample :
    LeftCover 34 w u ∧ invCount 34 w = 553 ∧ invCount 34 u = 554 ∧
    (keyH w_rank).natDegree = 552 ∧ (keyH u_rank).natDegree = 553 ∧
    ¬ Interlaces (keyH w_rank) (keyH u_rank) :=
  ⟨cover, w_length, u_length, w_numerator_degree, u_numerator_degree, not_interlaces⟩

end Example34

theorem not_left_interlacing : ¬ LeftInterlacing :=
  fun h => Example34.not_interlaces (h 34 _ _ Example34.w_rank Example34.u_rank Example34.cover)

end
end KeyLab
