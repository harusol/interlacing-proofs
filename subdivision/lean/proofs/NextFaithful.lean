import NextComplex
namespace Next
open Geo

theorem smallLabel {f : Face} (hf : f ∈ faces) {i : ℕ} (hi : i ∈ f) : i < 30 := by
  obtain ⟨_,t,ht,h⟩ := (canonical _).mp hf
  exact valid ht (h hi)

theorem card_pts {f : Face} (hf : f ∈ faces) : (pts f).card = f.length := by
  classical
  unfold pts
  have nd : f.Nodup := ((canonical _).mp hf).1.imp (fun h => Nat.ne_of_lt h)
  rw [Finset.card_image_of_injOn, List.toFinset_card_of_nodup nd]
  exact fun _ hi _ hj => labels (smallLabel hf (List.mem_toFinset.mp hi))
    (smallLabel hf (List.mem_toFinset.mp hj))

theorem hull_le {f g : Face} (hf : f ∈ faces) (hg : g ∈ faces) : hull f ⊆ hull g ↔ f ⊆ g := by
  refine ⟨fun h i hi => ?_,mono⟩
  by_contra hn
  obtain ⟨_,t,ht,hft⟩ := (canonical _).mp hf
  have hs : [i] ∈ faces := (canonical _).mpr ⟨by simp,t,ht,by simpa using hft hi⟩
  have hx := (faceMeet hs hg).le
    (show pos i ∈ hull [i] ∩ hull g from ⟨vertex (by simp),h (vertex hi)⟩)
  simp [common,hn,hull] at hx

theorem hull_eq {f g : Face} (hf : f ∈ faces) (hg : g ∈ faces) (eq : hull f = hull g) : f = g := by
  apply ((canonical _).mp hf).1.eq_of_mem_iff ((canonical _).mp hg).1
  exact fun _ => ⟨fun hi => (hull_le hf hg).mp eq.le hi,fun hi => (hull_le hg hf).mp eq.ge hi⟩

theorem commonFace {f g : Face} (hf : f ∈ faces) : common f g ∈ faces := by
  obtain ⟨h,t,ht,hs⟩ := (canonical _).mp hf
  exact (canonical _).mpr ⟨h.filter _,t,ht,fun _ hi => hs (List.mem_filter.mp hi).1⟩

theorem allFaces : restrict base = faces := by
  apply List.filter_eq_self.mpr
  intro f hf
  exact (List.mem_filter.mp ((actual (List.Sublist.refl base)).mpr ⟨hf,containedBase hf⟩)).2

theorem restriction_polys {s : Face} (hs : s.Sublist base) :
    H s.length = LaceMinor.hPoly s.length (Synthesis.vector s) ∧
    T s.length = H s.length - LaceMinor.hPoly (s.length-1) (bVector s) := by
  have h : s.length ≤ 4 := hs.length_le
  rw [Synthesis.restriction_eq _ hs,b_eq hs,H_eq h,T_eq h]
  exact ⟨rfl,rfl⟩

#print axioms card_pts
#print axioms hull_eq
#print axioms restriction_polys
end Next
