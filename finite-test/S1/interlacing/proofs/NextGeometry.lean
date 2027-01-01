import NextSteps
namespace Next
open Geo

theorem mono {s f : Face} (h : s ⊆ f) : hull s ⊆ hull f :=
  convexHull_mono (Set.image_mono (fun _ hi => h hi))

theorem original (i j : Fin 4) : pos i.val j = if i = j then 216 else 0 := by
  have eq : ∀ a b : Fin 4, coord (pt a.val) b.val = if a = b then 216 else 0 := by decide +kernel
  simp [pos,eq]

theorem inBase {i : ℕ} (hi : i < 30) : pos i ∈ hull base := by
  have h : ∀ k : Fin 30, coord (pt k.val) 0 + coord (pt k.val) 1 +
      coord (pt k.val) 2 + coord (pt k.val) 3 = 216 := by decide +kernel
  let w := fun j : Fin 4 => pos i j / 216
  have hw : ∑ j, w j = 1 := by
    have e : ∑ j, pos i j = 216 := by
      rw [Fin.sum_univ_four]
      unfold pos
      exact_mod_cast h ⟨i,hi⟩
    simp only [w,div_eq_mul_inv, ← Finset.sum_mul,e]
    norm_num
  have ex : ∑ j, w j • pos j.val = pos i := by
    funext k
    simp [Finset.sum_apply, original, w]
  rw [← ex]
  apply (convex_convexHull ℝ _).sum_mem _ hw
  · intro j _; apply vertex; fin_cases j <;> decide
  · intro j _; unfold w pos; positivity

theorem onFace {s : Face} (hs : s.Sublist base) : hull base ∩ flat s = hull s := by
  rw [carrier]
  have e : base.filter (keep s) = s := by
    have h : base.Pairwise (· < ·) := by decide
    apply (h.sublist List.filter_sublist).eq_of_mem_iff (h.sublist hs)
    intro i
    rw [List.mem_filter]
    by_cases hi : i ∈ base
    · have g : ∀ k ∈ base, support k = [k] := by decide +kernel
      simp [hi,keep,g _ hi]
    · exact iff_of_false (fun h => hi h.1) (fun h => hi (hs.subset h))
  rw [e]

theorem containedBase {f : Face} (hf : f ∈ faces) : hull f ⊆ hull base := by
  obtain ⟨_,t,ht,sub⟩ := (canonical _).mp hf
  apply convexHull_min _ (convex_convexHull ℝ _)
  rintro _ ⟨i,hi,rfl⟩
  exact inBase (valid ht (sub hi))

theorem actual {s f : Face} (hs : s.Sublist base) :
    f ∈ restrict s ↔ f ∈ faces ∧ hull f ⊆ hull s := by
  rw [geomRestriction, ← onFace hs]
  exact and_congr_right fun hf => ⟨Set.subset_inter (containedBase hf),fun h x hx => (h hx).2⟩

#print axioms actual
theorem restrictedCover {s : Face} (hs : s.Sublist base) (x : Space) :
    x ∈ hull s ↔ ∃ f ∈ restrict s, x ∈ hull f := by
  constructor
  · intro hx
    rw [← onFace hs] at hx
    obtain ⟨t,ht,xt⟩ := cover hx.1
    let v := (verts t).insertionSort (· ≤ ·)
    have xv : x ∈ hull v := mono (fun _ hi => (List.mem_insertionSort _).mpr hi) xt
    refine ⟨v.filter (keep s), (geomRestriction _ _).mpr ⟨(canonical _).mpr
      ⟨(orderedCells _ ht).filter _,t,ht,fun _ hi => (List.mem_insertionSort _).mp
        (List.mem_filter.mp hi).1⟩,?_⟩,?_⟩
    · rw [← carrier]; exact Set.inter_subset_right
    · rw [← carrier]; exact ⟨xv,hx.2⟩
  · rintro ⟨f,hf,hx⟩; exact ((actual hs).mp hf).2 hx

#print axioms restrictedCover
theorem faceIndependent {f : Face} (hf : f ∈ faces) :
    AffineIndependent ℝ (fun x : pos '' {i | i ∈ f} => x.val) := by
  obtain ⟨_,t,ht,sub⟩ := (canonical _).mp hf
  apply (independent ht).range.mono
  rintro _ ⟨i,hi,rfl⟩
  have h := sub hi
  rcases t with ⟨a,b,c,d⟩
  simp [verts] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩
  · exact ⟨3,rfl⟩

#print axioms faceIndependent
end Next
