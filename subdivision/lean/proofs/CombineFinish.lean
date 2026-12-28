import CombineCanonical
import CombineDirect

namespace Combine
open Polynomial LaceMinor Next
noncomputable section

/-- This deduction of the carrier counts uses no table of boundary or
interior face numbers. -/
theorem carrier_from_faces {s : Geo.Face} (hs : s.Sublist Geo.base) (i : ℕ) :
    vector (core s) i = recover faces s.length i := by
  apply from_restrictions Geo.base Geo.restrict core faces _ _ _ s hs i
  · intro t ht j hj; exact restricted_count ht hj
  · intro t ht; exact Next.split ht
  · intro t ht f hf; exact face_size ht (List.mem_filter.mp hf).1

theorem canonical_eq {s i : ℕ} (hs : s ≤ 4) (hi : i ≤ 4) :
    actual s i = recover faces s i := by
  have h := carrier_from_faces (rep_sub s) i
  rw [rep_length hs] at h
  rw [Combine.actual, coreCount_eq i (by omega)]
  exact h

theorem canonical_image {m : ℕ} (hm : m ≤ 4) (f : ℕ → ℤ) :
    imageH actual m f = imageH (recover faces) m f := by
  apply sumH_congr
  intro i hi
  apply Finset.sum_congr rfl
  intro s hs
  have := Finset.mem_range.mp hs
  rw [canonical_eq (by omega) (by omega)]

theorem theta_actual {m j : ℕ} (hm : m+1 ≤ 4) (hj : j ≤ m+1) :
    row actual (m+1) j = T (m+1) + X * (∑ i ∈ Finset.range j, row actual m i) +
      ∑ i ∈ Finset.Ico j (m+1), row actual m i := by
  rw [theta_rec direct_tri direct_totals hm (bVector (repFace (m+1)))
    (fun _ hi => boundary_entry (rep_sub _) (rep_length hm) hi) j hj, T, H_eq hm,
    Nat.add_sub_cancel]
  rfl

/-- Even non-linear extensions agreeing with the formal face-vector law
on the relevant ranks must have the prescribed rows. -/
theorem unique_rows {A : Counts} {n : ℕ} (V : ℕ → ℤ[X] → ℤ[X])
    (hv : ∀ m ≤ n, ∀ f, V m (sumH m f) = imageH A m f)
    {m j : ℕ} (hm : m ≤ n) (hj : j ≤ m) : V m (X^j) = row A m j := by
  rw [← monomial_pre m j hj, hv m hm, row]

theorem via_recurrence {A : Counts} (ht : Tri A 4) (hf : Totals A faces 4)
    (V : ℕ → ℤ[X] → ℤ[X]) (hv : ∀ m ≤ 4, ∀ f, V m (sumH m f) = imageH A m f) :
    ¬ TN (lace (fun j => V 4 (X^j.val))) := by
  apply not_TN_of_recurrence (fun m j => V m (X^j))
  · intro m hm
    rw [unique_rows V hv hm (Nat.zero_le m), start hf hm, h]
  · intro m hm j hj
    rw [unique_rows V hv hm hj, unique_rows V hv hm (Nat.le_of_lt hj),
      unique_rows V hv (show m-1 ≤ 4 by omega) (by omega), diff ht hm hj]

def induced (m : ℕ) := transform actual m

theorem counterexample :
    Realization ∧ Restrictions ∧ Strong.StrongFour H T ∧
    (∀ s : Geo.Face, s.Sublist Geo.base → ∀ i, vector (core s) i = recover faces s.length i) ∧
    (∀ m ≤ 4, ∀ f, induced m (sumH m f) = imageH (recover faces) m f) ∧
    (∀ m j : ℕ, m+1 ≤ 4 → j ≤ m+1 → row actual (m+1) j = T (m+1) +
      X * (∑ i ∈ Finset.range j, row actual m i) + ∑ i ∈ Finset.Ico j (m+1), row actual m i) ∧
    (fun j : Fin 5 => induced 4 (X^j.val)) = P ∧
    ((lace (fun j => induced 4 (X^j.val))).submatrix rowMap colMap).det = -232 ∧
    ¬ TN (lace (fun j => induced 4 (X^j.val))) := by
  have hu : ∀ m ≤ 4, ∀ f, induced m (sumH m f) = imageH (recover faces) m f := by
    intro m hm f
    rw [induced, law, canonical_image hm]
  have he : (fun j : Fin 5 => induced 4 (X^j.val)) = P := by
    funext j
    rw [induced, on_X actual (show j.val ≤ 4 by omega), actual_row]
  refine ⟨geometry, restrictions, strict, fun _ hs => carrier_from_faces hs, hu,
    fun _ _ hm hj => theta_actual hm hj, he, ?_, ?_⟩
  · rw [he, P_eq]; exact det_minor
  · exact via_recurrence (recover_tri faces 4) (recover_totals faces 4) (fun m => induced m) hu

#print axioms carrier_from_faces
#print axioms theta_actual
#print axioms via_recurrence
#print axioms counterexample
end
end Combine
