import CombineRec
import NextFinish

namespace Combine
open Polynomial LaceMinor
noncomputable section

def actual : Counts := fun s => Next.coreCount (Next.repFace s)

theorem actual_eq {s i : ℕ} (hs : s ≤ 4) (hi : i ≤ 4) :
    actual s i = Strong.carrier faces s i := by
  rw [actual, Next.c_eq (Next.rep_sub _) _ (by omega), Next.rep_length hs]

theorem actual_tri : Tri actual 4 := by
  have ht : ∀ s i : Fin 5, s < i → Strong.carrier faces s.val i.val = 0 := by decide
  intro i hi s hs
  rw [actual_eq (by omega) hi]
  exact ht ⟨s,by omega⟩ ⟨i,by omega⟩ hs

theorem actual_totals : Totals actual faces 4 := by
  intro m hm i hi
  rw [(Strong.compatible ⟨m,by omega⟩ ⟨i,by omega⟩).2]
  apply Finset.sum_congr rfl
  intro s hs
  have := Finset.mem_range.mp hs
  rw [actual_eq (by omega) (by omega)]

theorem refined_entry (f : List ℤ) {i : ℕ} (hi : i ≤ 4) :
    (Next.refineVector f)[i]?.getD 0 = refineF actual 4 (fun s => f[s]?.getD 0) i := by
  interval_cases i <;> rfl

theorem actual_image (f : List ℤ) :
    imageH actual 4 (fun s => f[s]?.getD 0) = hPoly 4 (Next.refineVector f) := by
  rw [← sumH_list]
  exact sumH_congr fun _ hi => (refined_entry _ hi).symm

theorem actual_row (j : Fin 5) : row actual 4 j.val = Next.P j := by
  rw [Next.P, ← actual_image]
  apply sumH_congr
  intro i _
  apply Finset.sum_congr rfl
  intro s hs
  have h := Finset.mem_range.mp hs
  interval_cases s <;> rfl

theorem nonTN : ¬ TN (lace (fun j => Next.U (X^j.val))) := by
  simp only [Next.monomial, ← actual_row]
  exact not_TN actual_tri actual_totals

#print axioms nonTN
end
end Combine
