import NextGeometry
namespace Next
open Geo
noncomputable section

theorem labels {i j : ℕ} (hi : i < 30) (hj : j < 30) (e : pos i = pos j) : i = j := by
  have h : ∀ a b : Fin 30, (∀ k : Fin 4, coord (pt a.val) k.val = coord (pt b.val) k.val) →
      a.val = b.val := by decide +kernel
  apply h ⟨i,hi⟩ ⟨j,hj⟩
  intro k
  exact Nat.cast_injective (R := ℝ) (congrFun e k)

def pts (s : Face) : Finset Space := by
  classical
  exact s.toFinset.image pos

theorem asSet (s : Face) : (pts s : Set Space) = pos '' {i | i ∈ s} := by
  classical
  simp [pts,Finset.coe_image]

theorem asHull (s : Face) : hull s = convexHull ℝ (pts s : Set Space) := by rw [asSet]; rfl

theorem ptsMono {f g : Face} (sub : f ⊆ g) : pts f ⊆ pts g := by
  rw [← Finset.coe_subset, asSet, asSet]
  exact Set.image_mono (fun _ hi => sub hi)

def common (f g : Face) := f.filter g.contains

@[simp] theorem inCommon (i : ℕ) (f g : Face) : i ∈ common f g ↔ i ∈ f ∧ i ∈ g := by
  simp [common]

theorem localMeet {t : Tet} (ht : t ∈ cells) {f g : Face} (hf : f ⊆ verts t)
    (hg : g ⊆ verts t) : hull f ∩ hull g = hull (common f g) := by
  have h : AffineIndependent ℝ (fun x : (pts (verts t) : Set Space) => x.val) := by
    rw [asSet]
    apply (independent ht).range.mono
    rintro _ ⟨i,hi,rfl⟩
    change i ∈ verts t at hi
    rcases t with ⟨a,b,c,d⟩
    simp [verts] at hi
    rcases hi with rfl|rfl|rfl|rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
  rw [asHull f, asHull g, ← h.convexHull_inter (ptsMono hf) (ptsMono hg), asSet, asSet,
    ← Set.image_inter_on (s := {i | i ∈ f}) (t := {i | i ∈ g}) (f := pos)
      (fun _ hi _ hj => labels (valid ht (hg hi)) (valid ht (hf hj))),hull]
  congr 2
  ext i
  simp

theorem faceMeet {f g : Face} (hf : f ∈ faces) (hg : g ∈ faces) :
    hull f ∩ hull g = hull (common f g) := by
  obtain ⟨_,t,ht,hft⟩ := (canonical _).mp hf
  obtain ⟨_,u,hu,hgu⟩ := (canonical _).mp hg
  apply Set.Subset.antisymm
  · rintro x ⟨xf,xg⟩
    have xc : x ∈ hull (common (verts t) (verts u)) :=
      (meet ht hu) ▸ (show x ∈ hull (verts t) ∩ hull (verts u) from ⟨mono hft xf,mono hgu xg⟩)
    have xt : common (verts t) (verts u) ⊆ verts t := fun i h => ((inCommon i _ _).mp h).1
    have yf := (localMeet ht hft xt).le (show x ∈ _ from ⟨xf,xc⟩)
    have yu : common f (common (verts t) (verts u)) ⊆ verts u := by
      intro i h; simp at h; exact h.2.2
    have z := (localMeet hu yu hgu).le (show x ∈ _ from ⟨yf,xg⟩)
    exact mono (by intro i h; simp at h ⊢; exact ⟨h.1.1,h.2⟩) z
  · exact Set.subset_inter (mono fun i hi => ((inCommon i _ _).mp hi).1)
      (mono fun i hi => ((inCommon i _ _).mp hi).2)

#print axioms labels
#print axioms faceMeet
end
end Next
