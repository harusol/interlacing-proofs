import NextTransform
namespace Next
open Polynomial LaceMinor
noncomputable section

def block (i : ℕ) : ℤ[X] := X^i * (1-X)^(4-i)

def imageBlock (s : ℕ) : ℤ[X] := ∑ i ∈ Finset.range 5,
  C (Strong.carrier faces s i) * block i

def matrixC : Matrix (Fin 5) (Fin 5) ℤ :=
  !![1,0,0,0,0;0,1,0,0,0;0,2,3,0,0;0,3,15,13,0;0,2,35,90,58]

theorem entries : ∀ i j : Fin 5, Strong.carrier faces i.val j.val = matrixC i j := by decide

theorem block_rhs (i : Fin 5) : imageBlock i.val =
    C (matrixC i 0) * block 0 + C (matrixC i 1) * block 1 + C (matrixC i ⟨2,by decide⟩) * block 2 +
    C (matrixC i ⟨3,by decide⟩) * block 3 + C (matrixC i ⟨4,by decide⟩) * block 4 := by
  unfold imageBlock
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
  simp only [← entries]
  rfl

theorem basisU (j : Fin 5) : U (X^j.val) = pack (table j) := by rw [monomial,P_eq,rows_eq]

set_option maxHeartbeats 800000 in
theorem block_eq (i : Fin 5) : U (block i.val) = imageBlock i.val := by
  have h0 := basisU 0
  have h1 := basisU 1
  have h2 := basisU ⟨2,by decide⟩
  have h3 := basisU ⟨3,by decide⟩
  have h4 := basisU ⟨4,by decide⟩
  norm_num [pack,table] at h0 h1 h2 h3 h4
  rw [block_rhs]
  fin_cases i <;> norm_num [block,matrixC]
  · rw [show ((1:ℤ[X])-X)^4 = 1 - 4 • X + 6 • X^2 - 4 • X^3 + X^4 by
      simp only [nsmul_eq_mul]; ring]
    rw [map_add,map_sub,map_add,map_sub,map_nsmul,map_nsmul,map_nsmul,h0,h1,h2,h3,h4]
    simp only [nsmul_eq_mul]; ring
  · rw [show (X:ℤ[X]) * (1-X)^3 = X - 3 • X^2 + 3 • X^3 - X^4 by
      simp only [nsmul_eq_mul]; ring]
    rw [map_sub,map_add,map_sub,map_nsmul,map_nsmul,h1,h2,h3,h4]
    simp only [nsmul_eq_mul]; ring
  · rw [show (X:ℤ[X])^2 * (1-X)^2 = X^2 - 2 • X^3 + X^4 by
      simp only [nsmul_eq_mul]; ring]
    rw [map_add,map_sub,map_nsmul,h2,h3,h4]
    simp only [nsmul_eq_mul]; ring
  · rw [show (X:ℤ[X])^3 * (1-X) = X^3 - X^4 by ring,map_sub,h3,h4]
    ring
  · rw [h4]; ring

theorem h_expand (f : List ℤ) : hPoly 4 f = ∑ i ∈ Finset.range 5, (f[i]?.getD 0) • block i := by
  unfold hPoly
  apply Finset.sum_congr rfl
  intro i _
  rw [block,mul_assoc]
  exact (Polynomial.smul_eq_C_mul _).symm

theorem law (f : List ℤ) : U (hPoly 4 f) = hPoly 4 (refineVector f) := by
  rw [h_expand,h_expand,refine_eq,map_sum]
  calc
    _ = ∑ s ∈ Finset.range 5, ∑ i ∈ Finset.range 5,
        ((f[s]?.getD 0) * Strong.carrier faces s i) • block i := by
      apply Finset.sum_congr rfl
      intro s hs
      rw [map_smul,show U (block s) = imageBlock s from block_eq ⟨s,Finset.mem_range.mp hs⟩,
        imageBlock]
      simp only [zsmul_eq_mul,Finset.mul_sum,Int.cast_mul,mul_assoc]
      apply Finset.sum_congr rfl
      intro i _
      have he := Polynomial.C_eq_intCast (R := ℤ) (Strong.carrier faces s i)
      rw [Int.cast_id] at he
      rw [he]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      have h : (Strong.subdivide faces f)[i]?.getD 0 =
          ∑ s ∈ Finset.range 5, (f[s]?.getD 0) * Strong.carrier faces s i := by
        have hl := Finset.mem_range.mp hi
        interval_cases i <;> rfl
      rw [h,Finset.sum_smul]

theorem law_sum (f : List ℤ) : hPoly 4 (refineVector f) =
    ∑ j : Fin 5, (hPoly 4 f).coeff j.val • P j := by rw [← law,apply_U]

#print axioms block_eq
#print axioms law_sum
end
end Next
