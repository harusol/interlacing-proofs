import SplineBinet
import Mathlib.Algebra.BigOperators.Finprod

noncomputable section
namespace Spline
open Matrix Finset
variable {R I J K : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
  [LinearOrder I] [LinearOrder J] [LinearOrder K]

/-- For each entry one has an exact finite dot product, including all nonzero terms. -/
def LocalProduct (U : Matrix I J R) (V : Matrix J K R) (W : Matrix I K R) : Prop :=
  ∀ i k, ∃ s : Finset J, (∀ j, j ∉ s → U i j * V j k = 0) ∧
    W i k = ∑ j ∈ s, U i j * V j k

theorem TN.localProduct {U : Matrix I J R} {V : Matrix J K R} {W : Matrix I K R}
    (hu : TN U) (hv : TN V) (h : LocalProduct U V W) : TN W := by
  intro n r c hr hc
  choose s hs he using h
  let t := univ.biUnion (fun a : Fin n => univ.biUnion (fun b : Fin n => s (r a) (c b)))
  have ht : StrictMono (fun j : t => (j : J)) := fun _ _ hlt => hlt
  have hm := (hu.select strictMono_id ht).mul (hv.select ht strictMono_id)
  have heq : W.submatrix r c =
      (U.submatrix id (fun j : t => (j : J)) * V.submatrix (fun j : t => (j : J)) id).submatrix r c := by
    ext a b
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, id_eq, he]
    rw [Finset.sum_coe_sort t (fun j => U (r a) j * V j (c b))]
    apply Finset.sum_subset
    · intro j hj
      exact mem_biUnion.mpr ⟨a, mem_univ _, mem_biUnion.mpr ⟨b, mem_univ _, hj⟩⟩
    · exact fun j _ hj => hs (r a) (c b) j hj
  rw [heq]
  exact hm n r c hr hc

variable {U : Matrix I J R} {V : Matrix J K R} {W : Matrix I K R}

omit [LinearOrder R] [IsStrictOrderedRing R] [LinearOrder I] [LinearOrder J] [LinearOrder K] in
theorem LocalProduct.entry (h : LocalProduct U V W) (i : I) (k : K) :
    W i k = ∑ᶠ j : J, U i j * V j k := by
  obtain ⟨s, hs, he⟩ := h i k
  rw [he]
  symm
  apply finsum_eq_sum_of_support_subset
  exact fun j hj => by_contra (fun hj' => hj (hs j hj'))

theorem TN.finsum {U : Matrix I J R} {V : Matrix J K R} (hu : TN U) (hv : TN V)
    (hfin : ∀ i k, (Function.support (fun j => U i j * V j k)).Finite) :
    TN (Matrix.of (fun i k => ∑ᶠ j, U i j * V j k)) := by
  apply hu.localProduct hv
  intro i k
  refine ⟨(hfin i k).toFinset, ?_, finsum_eq_sum_of_support_subset _ ?_⟩
  · intro j hj
    simpa only [Set.Finite.mem_toFinset, Function.mem_support, not_not] using hj
  · exact fun j hj => (hfin i k).mem_toFinset.mpr hj

#print axioms TN.localProduct
#print axioms TN.finsum
end Spline
