import NextFaithful
namespace Next
open Geo Polynomial
noncomputable section

/-- Boundary is the union of the original codimension-one faces, triangulated
by the separate restrictions. Lists of faces include the empty face. -/
theorem boundary_cover {s : Face} (hs : s.Sublist base) (x : Space) :
    (∃ j ∈ s, x ∈ hull (facet s j)) ↔ ∃ f ∈ border s, x ∈ hull f := by
  constructor
  · rintro ⟨j,hj,hx⟩
    have ht : (facet s j).Sublist base := List.filter_sublist.trans hs
    obtain ⟨f,hf,hx⟩ := (restrictedCover ht x).mp hx
    obtain ⟨h1,h2⟩ := (actual ht).mp hf
    exact ⟨f,(boundaryFaces hs).mpr ⟨h1,j,hj,h2⟩,hx⟩
  · rintro ⟨f,hf,hx⟩
    obtain ⟨_,j,hj,h⟩ := (boundaryFaces hs).mp hf
    exact ⟨j,hj,h hx⟩

/-- Verification of the triangulation in a vertex-list model. -/
structure Realization : Prop where
  simplex : AffineIndependent ℝ (fun i : Fin 4 => pos i.val)
  size : base.length = 4
  whole : restrict base = faces
  distinct : faces.Nodup
  ordered : ∀ f ∈ faces, f.Pairwise (· < ·)
  faithful : ∀ f ∈ faces, ∀ g ∈ faces, hull f = hull g → f = g
  vertices : ∀ f ∈ faces, (pts f).card = f.length
  independent : ∀ f ∈ faces, AffineIndependent ℝ (fun x : pos '' {i | i ∈ f} => x.val)
  closed : ∀ f ∈ faces, ∀ g : Face, g.Sublist f → g ∈ faces
  meet : ∀ f ∈ faces, ∀ g ∈ faces, common f g ∈ faces ∧ hull f ∩ hull g = hull (common f g)
  restrict_exact : ∀ s : Face, s.Sublist base → ∀ f, f ∈ restrict s ↔ f ∈ faces ∧ hull f ⊆ hull s
  cover : ∀ s : Face, s.Sublist base → ∀ x, x ∈ hull s ↔ ∃ f ∈ restrict s, x ∈ hull f
  pure : ∀ s : Face, s.Sublist base → ∀ f ∈ restrict s, f.length ≤ s.length ∧
    ∃ g ∈ restrict s, g.length = s.length ∧ f ⊆ g
  uniform : ∀ s : Face, s.Sublist base → (restrict s).Nodup ∧ counts (restrict s) = target s.length

theorem geometry : Realization := by
  refine ⟨baseIndependent,rfl,allFaces, List.nodup_dedup _,fun _ h => ((canonical _).mp h).1,
    fun _ hf _ hg => hull_eq hf hg,fun _ hf => card_pts hf,fun _ hf => faceIndependent hf,?_,
    fun _ hf _ hg => ⟨commonFace hf,faceMeet hf hg⟩,fun _ h _ => actual h,
    fun _ h => restrictedCover h,fun _ hs _ hf => ⟨face_size hs hf,pure hs hf⟩,
    fun _ hs => ⟨unique _,Geo.uniform _ hs⟩⟩
  intro f hf g h
  rw [← allFaces] at hf ⊢
  exact down (List.Sublist.refl base) hf h

/-- The boundary and the partition used for subdivision both refer to
these same geometric restrictions. -/
structure Restrictions : Prop where
  shell : ∀ s : Face, s.Sublist base → (border s).Nodup ∧
    (∀ f, f ∈ border s ↔ f ∈ faces ∧ ∃ j ∈ s, hull f ⊆ hull (facet s j)) ∧
    (∀ x, (∃ j ∈ s, x ∈ hull (facet s j)) ↔ ∃ f ∈ border s, x ∈ hull f)
  owner : ∀ s : Face, s.Sublist base → ∀ f, f ∈ core s ↔ f ∈ faces ∧ hull f ⊆ hull s ∧
    ∀ a : Face, a.Sublist base → hull f ⊆ hull a → s ⊆ a
  parts : ∀ s : Face, s.Sublist base → (restrict s).Perm (s.sublists.flatMap core)
  coreSize : ∀ s : Face, s.Sublist base → ∀ i < 5,
    ((core s).countP (fun f => f.length == i) : ℤ) = coreCount (repFace s.length) i
  polys : ∀ s : Face, s.Sublist base →
    H s.length = LaceMinor.hPoly s.length (Synthesis.vector s) ∧
    T s.length = H s.length - LaceMinor.hPoly (s.length-1) (bVector s)
  refined : ∀ s : Face, s.Sublist base → vec (restrict s) = refineVector (vec s.sublists)

theorem restrictions : Restrictions := by
  refine ⟨fun _ hs => ⟨(unique _).filter _,fun _ => boundaryFaces hs,boundary_cover hs⟩,
    fun _ hs _ => minimal hs,fun _ hs => split hs,?_,fun _ hs => restriction_polys hs,
    fun _ hs => allLaw hs⟩
  intro s hs i hi
  rw [← coreCount_eq i hi,c_eq hs i hi,c_eq (rep_sub _) i hi,rep_length hs.length_le]

open LaceMinor in
theorem unique_images (V : ℤ[X] → ℤ[X])
    (hv : ∀ f : List ℤ, f.length = 5 → V (hPoly 4 f) = hPoly 4 (refineVector f)) :
    (fun j : Fin 5 => V (X^j.val)) = P := by
  funext j
  rw [← Strong.preimageX_eq j, hv _ (by simp [Strong.preimageX])]
  rfl

open LaceMinor in
theorem counterexample :
    Realization ∧ Restrictions ∧ Strong.StrongFour H T ∧
    (∀ f, U (hPoly 4 f) = hPoly 4 (refineVector f)) ∧
    (∀ f, hPoly 4 (refineVector f) = ∑ j : Fin 5, (hPoly 4 f).coeff j.val • P j) ∧
    (fun j : Fin 5 => U (X^j.val)) = P ∧
    StrictMono rowMap ∧ StrictMono colMap ∧
    ((lace P).submatrix rowMap colMap).det = -232 ∧ ¬ TN (lace P) := by
  refine ⟨geometry,restrictions,strict,law,law_sum,funext monomial,row_mono,col_mono,?_⟩
  rw [P_eq]
  exact ⟨det_minor,lace_not_TN⟩

#print axioms geometry
#print axioms restrictions
#print axioms face_law
#print axioms unique_images
#print axioms counterexample
end
end Next
