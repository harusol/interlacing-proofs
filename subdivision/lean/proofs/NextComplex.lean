import NextSum
namespace Next
open Geo

def top (s : Face) := (restrict s).filter (fun g => g.length == s.length)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pureCheck : base.sublists.all (fun s => (restrict s).all (fun f =>
    (top s).any fun g => f.all g.contains)) = true := by decide +kernel

theorem pure {s f : Face} (hs : s.Sublist base) (hf : f ∈ restrict s) :
    ∃ g ∈ restrict s, g.length = s.length ∧ f ⊆ g := by
  obtain ⟨g,hg,h⟩ := List.any_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp pureCheck s (List.mem_sublists.mpr hs)) f hf)
  obtain ⟨h1,h2⟩ := List.mem_filter.mp hg
  exact ⟨g,h1,eq_of_beq h2,fun i hi => List.contains_iff_mem.mp (List.all_eq_true.mp h i hi)⟩

theorem down {s f g : Face} (hs : s.Sublist base) (hf : f ∈ restrict s) (h : g.Sublist f) :
    g ∈ restrict s := by
  rw [actual hs,canonical] at hf ⊢
  obtain ⟨⟨hp,t,ht,hf⟩,hg⟩ := hf
  exact ⟨⟨hp.sublist h,t,ht,h.subset.trans hf⟩,(mono h.subset).trans hg⟩

theorem baseIndependent : AffineIndependent ℝ (fun i : Fin 4 => pos i.val) := by
  apply LinearIndependent.affineIndependent
  rw [Fintype.linearIndependent_iff]
  intro g he i
  have e := congrFun he i
  simp [Finset.sum_apply,original] at e
  exact e

theorem allLaw {s : Face} (hs : s.Sublist base) :
    vec (restrict s) = refineVector (vec s.sublists) := by
  apply face_law _ _ core _ (split hs)
  · intro a ha i hi
    have sub := (List.mem_sublists.mp ha).trans hs
    rw [← coreCount_eq i hi,c_eq sub i hi,c_eq (rep_sub _) i hi,rep_length sub.length_le]
  · intro a ha
    exact Nat.lt_succ_of_le ((List.mem_sublists.mp ha).trans hs).length_le

theorem geometricH (s : Face) (hs : s.Sublist base) :
    LaceMinor.hPoly 4 (vec (restrict s)) =
      ∑ j : Fin 5, (LaceMinor.hPoly 4 (vec s.sublists)).coeff j.val • P j := by
  rw [allLaw hs, law_sum]

#print axioms pure
#print axioms baseIndependent
#print axioms geometricH
end Next
