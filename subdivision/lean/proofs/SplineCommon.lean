import SplineSection

noncomputable section
namespace Spline
open Matrix Polynomial Finset
variable {R : Type*} [CommRing R] {q : ℕ} [NeZero q] {r a : ℕ}

def sample (r a : ℕ) (b : R[X]) (P : Fin q → R[X]) : Fin q → R[X] :=
  fun j => sect r a (b * P j)

theorem convolution (ha : a < r) (b : R[X]) (P : Fin q → R[X]) :
    LocalProduct ((Lace P).submatrix (stride q r) id) (rightFactor r a b)
      (Lace (sample r a b P)) := by
  intro x k
  let u : ℤ := x / q
  let j := slot q x
  refine ⟨Icc (r*u) (r*k+a), ?_, ?_⟩
  · intro l hl
    rw [mem_Icc] at hl
    have he : x = block u j := (block_eta q x).symm
    rw [Matrix.submatrix_apply, id_eq, he, stride_block, Lace_block]
    change coeffZ (P j) _ * coeffZ b (r*k+a-l) = 0
    by_cases h : l < r*u
    · rw [coeffZ, if_pos (by omega), zero_mul]
    · have hz : coeffZ b (r*k+a-l) = 0 := if_pos (by omega)
      rw [hz, mul_zero]
  · have he : x = block u j := (block_eta q x).symm
    rw [he, Lace_block, sample, coeffZ_sect ha,
      show (r : ℤ)*(k-u)+a = r*k+a-r*u by ring, coeffZ_mul]
    apply sum_congr rfl
    intro l _
    rw [Matrix.submatrix_apply, id_eq, stride_block, Lace_block]
    rfl

theorem Lace_sample (ha : a < r) (b : R[X]) (P : Fin q → R[X]) (u k : ℤ) (j : Fin q) :
    Lace (sample r a b P) (block u j) k =
      ∑ᶠ l : ℤ, Lace P (block (r*u) j) l * coeffZ b (r*k+a-l) := by
  rw [(convolution ha b P).entry]
  simp only [Matrix.submatrix_apply, stride_block, id_eq, rightFactor]

def colors (R : Type*) [CommRing R] (r m : ℕ) : R[X] :=
  (∑ d ∈ range r, X ^ d) ^ m

variable [LinearOrder R] [IsStrictOrderedRing R]

theorem TN.sample_of_mask {P : Fin q → R[X]} {b : R[X]} (hp : TN (Lace P))
    (hb : TN (Mask r b)) (ha : a < r) : TN (Lace (sample r a b P)) :=
  (hp.select (stride_mono q r (by omega)) strictMono_id).localProduct
    (hb.rightFactor_of_mask a) (convolution ha b P)

/-- The only extra TN input for common sections is the *strided* refinement mask. -/
theorem common_section (m : ℕ) (ha : a < r) (hb : TN (Mask r (colors R r m)))
    (P : Fin q → R[X]) (hp : TN (Lace P)) :
    TN (Lace (fun j => sect r a (colors R r m * P j))) :=
  hp.sample_of_mask hb ha

#print axioms convolution
#print axioms Lace_sample
#print axioms common_section
end Spline
