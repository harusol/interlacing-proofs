import Infinite.Scale
import KeyLab.Counterexample

/-!
An explicit indecomposable left weak cover failing staircase numerator
interlacing in every rank n ≥ 29. The two fixed complements are specified
by their first twelve entries and the assertion that later entries are fixed.
-/
namespace KeyLab
noncomputable section
namespace Unbounded

def patternW := perm Example29.a
def patternG := Example29.u.trans (rev 29)

theorem patterns :
    oneLine 12 patternW = [1,2,3,4,5,6,7,11,12,10,8,9] ∧
    oneLine 12 patternG = [1,2,3,4,5,6,7,10,12,11,8,9] := by
  decide +kernel

theorem pattern_rank : InRank 12 patternW ∧ InRank 12 patternG := by
  have hv : Valid 12 Example29.a := by simp [Valid, Example29.a]
  refine ⟨hv.inRank,?_⟩
  intro i hi
  by_cases he : i < 29
  · have hx : (List.range 29).all (fun j => decide (12 ≤ j → patternG j = j)) = true := by
      decide +kernel
    exact (of_decide_eq_true ((List.all_eq_true.mp hx) i (List.mem_range.mpr he))) hi
  rw [patternG,Equiv.trans_apply,Example29.u_rank i (by omega),rev_rank _ i (by omega)]

lemma at_base (z : Perm) : lift29 29 z = z := by
  ext i
  simp only [lift29,Equiv.trans_apply,rev_twice]

theorem rank_29 : w 29 = Example29.w ∧ g 29 = Example29.u :=
  ⟨at_base _,at_base _⟩

theorem not_interlaces {n : ℕ} (hn : 29 ≤ n) :
    ¬ Interlaces (keyH (w_rank hn)) (keyH (g_rank hn)) := by
  rintro (⟨_,hi⟩|⟨hd,_⟩)
  · exact no_interlacing hn hi
  obtain ⟨hx,hy⟩ := degrees hn
  omega

/-- The exact witnesses. The index n-11 is zero-based. -/
theorem family (n : ℕ) (hn : 29 ≤ n) :
    w n = patternW.trans (rev n) ∧ g n = patternG.trans (rev n) ∧
    g n = left (n-11) (w n) ∧ LeftCover n (w n) (g n) ∧
    Indecomposable n (w n) ∧ Indecomposable n (g n) ∧
    invCount n (w n) + 8 = (n*n-n)/2 ∧ invCount n (g n) + 7 = (n*n-n)/2 ∧
    (keyH (w_rank hn)).natDegree + 1 = invCount n (w n) ∧
    (keyH (g_rank hn)).natDegree = invCount n (w n) ∧
    ¬ Interlaces (keyH (w_rank hn)) (keyH (g_rank hn)) := by
  have hw := (w_length hn).trans (pairs_eq n)
  obtain ⟨iw,ig⟩ := indecomposable hn
  obtain ⟨dw,dg⟩ := degrees hn
  refine ⟨w_complement n,g_complement n,swap hn,cover hn,iw,ig,hw,?_,dw,dg,not_interlaces hn⟩
  rw [g_length hn]
  exact hw

end Unbounded

open Unbounded

theorem all_ge_29_indecomposable (n : ℕ) (hn : 29 ≤ n) :
    ∃ (v z : Perm) (hv : InRank n v) (hz : InRank n z),
      LeftCover n v z ∧ Indecomposable n v ∧ Indecomposable n z ∧
      (keyH hv).natDegree + 1 = (keyH hz).natDegree ∧
      ¬ Interlaces (keyH hv) (keyH hz) := by
  obtain ⟨_,_,_,hc,iv,iz,_,_,dw,dg,h⟩ := family n hn
  exact ⟨w n,g n,w_rank hn,g_rank hn,hc,iv,iz,dw.trans dg.symm,h⟩

end
end KeyLab
