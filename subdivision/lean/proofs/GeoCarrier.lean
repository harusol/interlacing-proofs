import GeoMeet
import GeoFaces

namespace Geo
noncomputable section

/-- Coordinate flat cutting out the original face on s in the ambient simplex. -/
def flat (s : Face) : Set Space := {x | ∀ j : Fin 4, j.val ∉ s → x j = 0}

def cut (s : Face) (x : Space) : ℝ := ∑ j : Fin 4, if j.val ∈ s then 0 else x j

def keep (s : Face) (i : Nat) := (support i).all fun j => s.contains j

theorem keep_iff (s : Face) (i : Nat) : keep s i = true ↔ pos i ∈ flat s := by
  simp only [keep, List.all_eq_true, support, List.mem_filter, bne_iff_ne,
    List.contains_iff_mem, flat, Set.mem_setOf_eq, pos, Nat.cast_eq_zero]
  constructor
  · intro h j hj
    by_contra ne
    have hjb : j.val ∈ base := by fin_cases j <;> decide
    exact hj (h _ ⟨hjb, ne⟩)
  · rintro h j ⟨hb, ne⟩
    by_contra hj
    have lt : j < 4 := by simp [base] at hb; omega
    exact ne (h ⟨j,lt⟩ hj)

theorem flat_convex (s : Face) : Convex ℝ (flat s) := by
  intro x hx y hy a b _ _ _ j hj
  simp [hx j hj, hy j hj]

theorem cut_lin (s : Face) (x y : Space) (a b : ℝ) :
    cut s (a • x + b • y) = a * cut s x + b * cut s y := by
  unfold cut
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i.val ∈ s <;> simp [hi]

theorem carrier (s f : Face) : hull f ∩ flat s = hull (f.filter (keep s)) := by
  have small : hull (f.filter (keep s)) ⊆ flat s := by
    refine convexHull_min ?_ (flat_convex s)
    rintro _ ⟨i,hi,rfl⟩
    exact (keep_iff _ _).mp (List.mem_filter.mp hi).2
  apply Set.Subset.antisymm
  · have aux : hull f ⊆ {x | 0 ≤ cut s x ∧
        (cut s x = 0 → x ∈ hull (f.filter (keep s)))} := by
      apply hull_side (convex_convexHull ℝ _) _ (cut_lin s)
      intro i hi
      have nn : ∀ j : Fin 4, j ∈ Finset.univ →
          0 ≤ (if j.val ∈ s then (0 : ℝ) else pos i j) := by
        intro j _
        split
        · exact le_rfl
        · exact Nat.cast_nonneg _
      refine ⟨Finset.sum_nonneg nn, fun z => subset_convexHull ℝ _ ?_⟩
      refine ⟨i, List.mem_filter.mpr ⟨hi, (keep_iff _ _).mpr ?_⟩, rfl⟩
      intro j hj
      simpa [hj] using (Finset.sum_eq_zero_iff_of_nonneg nn).mp z j (Finset.mem_univ j)
    rintro x ⟨h, hx⟩
    apply (aux h).2
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : j.val ∈ s
    · simp [hj]
    · simp [hj, hx j hj]
  · exact Set.subset_inter (convexHull_mono (Set.image_mono fun _ hi =>
      (List.mem_filter.mp hi).1)) small

theorem geomRestriction (s f : Face) : f ∈ restrict s ↔ f ∈ faces ∧ hull f ⊆ flat s := by
  rw [restrict, List.mem_filter, contained, List.all_eq_true]
  apply and_congr_right
  intro _
  constructor
  · intro h
    apply convexHull_min _ (flat_convex s)
    rintro _ ⟨i, hi, rfl⟩
    exact (keep_iff _ _).mp (h i hi)
  · intro h i hi
    exact (keep_iff _ _).mpr (h (subset_convexHull ℝ _ ⟨i, hi, rfl⟩))

#print axioms carrier
#print axioms geomRestriction
end
end Geo
