import FiniteKey.Audit
import Infinite

/-!
The final theorem below speaks only about finite permutations, products
of adjacent swaps, isobaric divided differences in finitely many variables,
ordinary generating functions, and inequalities on indexed roots.
-/
namespace Staircase
noncomputable section
open KeyLab.Unbounded

lemma ofFn_range {n : ℕ} (f : ℕ → ℕ) :
    List.ofFn (fun i : Fin n => f i.val) = (List.range n).map f := by
  apply List.ext_getElem
  · simp
  intro i hi hi'
  simp

lemma complement_restrict {n : ℕ} {z p : KeyLab.Perm} (hz : KeyLab.InRank n z)
    (hp : KeyLab.InRank 12 p) (hn : 12 ≤ n) (he : z = p.trans (KeyLab.rev n)) :
    complementRow (restrict hz) = KeyLab.oneLine 12 p ++ List.range' 13 (n-12) := by
  have h : complementRow (restrict hz) = (List.range n).map (fun i => p i + 1) := by
    rw [complementRow,← ofFn_range]
    apply congrArg List.ofFn
    funext i
    change n - z i.val = p i.val + 1
    have hi := (hp.weaken hn).lt i.isLt
    rw [he,Equiv.trans_apply,KeyLab.rev_lt hi]
    omega
  rw [h,KeyLab.oneLine,show List.range n = List.range (12+(n-12)) by rw [Nat.add_sub_of_le hn],
    List.range_add,List.map_append,List.map_map,List.range'_eq_map_range]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply,hp _ (show 12 ≤ 12+i by omega)]
  omega

/-- An explicit left step in every rank from 29, with both complement
rows and exact degrees. This statement has no infinite-variable data. -/
theorem every_rank (n : ℕ) (hn : 29 ≤ n) :
    ∃ (w g : Equiv.Perm (Fin n)) (f h : Polynomial ℝ),
      complementRow w = [1,2,3,4,5,6,7,11,12,10,8,9] ++ List.range' 13 (n-12) ∧
      complementRow g = [1,2,3,4,5,6,7,10,12,11,8,9] ++ List.range' 13 (n-12) ∧
      LeftStep w g ∧ Staircase.Indecomposable w ∧ Staircase.Indecomposable g ∧
      inversions w + 8 = (n*n-n)/2 ∧ inversions g + 7 = (n*n-n)/2 ∧
      Numerator w f ∧ Numerator g h ∧ f.natDegree + 1 = inversions w ∧
      h.natDegree = inversions w ∧ ¬ Interlaces f h := by
  obtain ⟨hw,hg,_,hc,iw,ig,vw,vg,dw,dg,hni⟩ := family n hn
  have hx := w_rank hn
  have hy := g_rank hn
  refine ⟨restrict hx,restrict hy,KeyLab.keyH hx,KeyLab.keyH hy,?_,?_,
    (step_restrict hx hy).mpr hc,(indecomp_restrict hx).mpr iw,(indecomp_restrict hy).mpr ig,
    ?_,?_,(numerator_restrict hx _).mpr rfl,(numerator_restrict hy _).mpr rfl,?_,?_,?_⟩
  · rw [complement_restrict hx pattern_rank.1 (by omega) hw,patterns.1]
  · rw [complement_restrict hy pattern_rank.2 (by omega) hg,patterns.2]
  · rwa [inv_restrict]
  · rwa [inv_restrict]
  · rwa [inv_restrict]
  · rwa [inv_restrict]
  exact fun h => hni ((interlaces_iff _ _).mp h)

/-- Any finite cover property quantified as in Definitions.lean fails. -/
theorem not_left_interlacing : ¬ LeftInterlacing := by
  intro h
  obtain ⟨w,g,f,q,_,_,hc,_,_,_,_,hf,hq,_,_,hni⟩ := every_rank 29 (by decide)
  exact hni (h 29 w g f q hc hf hq)

end
end Staircase
