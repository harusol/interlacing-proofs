import CombineGeo
import CombineParts

namespace Combine
open Polynomial LaceMinor Next
noncomputable section

theorem restricted_count {s : Geo.Face} (hs : s.Sublist Geo.base) {i : ℕ} (hi : i ≤ s.length) :
    (faces s.length)[i]?.getD 0 = vector (Geo.restrict s) i := by
  have h : s.length ≤ 4 := hs.length_le
  rw [← Synthesis.restriction_eq s hs, Synthesis.vector]
  generalize s.length = m at *
  interval_cases m <;> interval_cases i <;> rfl

theorem direct_totals : Totals actual faces 4 := by
  apply totals_from_partition actual faces 4 repFace (fun m => Geo.restrict (repFace m)) core
    (fun _ hm => rep_length hm) _ (fun m _ => Next.split (rep_sub m))
  · intro m hm a ha i hi
    exact restrictions.coreSize a ((List.mem_sublists.mp ha).trans (rep_sub m)) i (by omega)
  · intro m hm i hi
    have h := restricted_count (rep_sub m) (i := i) (by rw [rep_length hm]; exact hi)
    rw [rep_length hm] at h
    exact h

theorem direct_tri : Tri actual 4 := by
  intro i hi s hs
  rw [Combine.actual, coreCount_eq i (by omega)]
  suffices (core (repFace s)).countP (fun f => f.length == i) = 0 by rw [this, Nat.cast_zero]
  apply List.countP_eq_zero.mpr
  intro f hf hfi
  have h := face_size (rep_sub s) (List.mem_filter.mp hf).1
  rw [rep_length (by omega), eq_of_beq hfi] at h
  omega

theorem geometric_law {s : Geo.Face} (hs : s.Sublist Geo.base) :
    sumH s.length (vector (Geo.restrict s)) =
      transform actual s.length (sumH s.length (vector s.sublists)) := by
  apply subdivision actual _ _ _ core _ (Next.split hs)
  · intro a ha i hi
    have h : s.length ≤ 4 := hs.length_le
    exact restrictions.coreSize a ((List.mem_sublists.mp ha).trans hs) i (by omega)
  · intro a ha
    exact (List.mem_sublists.mp ha).length_le

theorem boundary_entry {s : Geo.Face} (hs : s.Sublist Geo.base) {m : ℕ} (he : s.length = m+1)
    {i : ℕ} (hi : i ≤ m) :
    (bVector s)[i]?.getD 0 = refineF actual m (shell m) i := by
  have hm : m+1 ≤ 4 := he ▸ hs.length_le
  have h := direct_totals _ hm i (by omega)
  rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul] at h
  rw [b_eq hs, he, refineF]
  have hc := actual_eq hm (show i ≤ 4 by omega)
  rw [Strong.carrier] at hc
  have hsum : (∑ k ∈ Finset.range (m+1), shell m k * actual k i) =
      ∑ k ∈ Finset.range (m+1), ((m+1).choose k : ℤ) * actual k i := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [shell, if_pos (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]
  rw [hsum]
  omega

#print axioms geometric_law
#print axioms direct_tri
#print axioms direct_totals
#print axioms boundary_entry
end
end Combine
