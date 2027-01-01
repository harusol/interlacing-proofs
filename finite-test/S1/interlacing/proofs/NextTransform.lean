import NextCarrier
namespace Next
open Polynomial LaceMinor
noncomputable section

-- Representatives of each original face size.
def repFace (s : ℕ) := Geo.base.take s

theorem rep_sub (s : ℕ) : (repFace s).Sublist Geo.base := List.take_sublist _ _

theorem rep_length {s : ℕ} (h : s ≤ 4) : (repFace s).length = s := by
  rw [repFace, List.length_take]
  exact Nat.min_eq_left h

-- Actual numbers of new faces per old face, not inclusion-exclusion values.
def refineVector (f : List ℤ) := (List.range 5).map fun i =>
  ∑ s ∈ Finset.range 5, (f[s]?.getD 0) * coreCount (repFace s) i

theorem refine_eq (f : List ℤ) : refineVector f = Strong.subdivide faces f := by
  apply List.map_congr_left
  intro i hi
  apply Finset.sum_congr rfl
  intro s hs
  rw [c_eq (rep_sub s) i (List.mem_range.mp hi), rep_length (Nat.le_of_lt_succ (Finset.mem_range.mp hs))]

def H (m : ℕ) := hPoly m (Synthesis.vector (repFace m))
def T (m : ℕ) := H m - hPoly (m-1) (bVector (repFace m))

theorem H_eq {m : ℕ} (hm : m ≤ 4) : H m = h m := by
  rw [H,Synthesis.restriction_eq _ (rep_sub m),rep_length hm,h]

theorem T_eq {m : ℕ} (hm : m ≤ 4) : T m = Strong.theta m := by
  rw [T,H_eq hm,b_eq (rep_sub m),rep_length hm,Strong.theta]

theorem strict : Strong.StrongFour H T := by
  constructor
  · intro m lo hi; rw [H_eq (by omega)]; exact Strong.strong.hReal m lo hi
  · intro m lo hi; rw [T_eq hi]; exact Strong.strong.tNonneg m lo hi
  · intro m lo hi; rw [T_eq hi]; exact Strong.strong.tDegree m lo hi
  · intro m lo hi; rw [T_eq hi]; exact Strong.strong.tReal m lo hi
  · intro m lo hi; rw [T_eq hi,H_eq (by omega)]; exact Strong.strong.inter m lo hi

def P (j : Fin 5) := hPoly 4 (refineVector (Strong.preimageX j))

theorem P_eq : P = rows := by
  funext j
  rw [P,refine_eq, ← Strong.transform_eq]
  rfl

def U : ℤ[X] →ₗ[ℤ] ℤ[X] := ∑ j : Fin 5, (lcoeff ℤ j.val).smulRight (P j)

theorem apply_U (p : ℤ[X]) : U p = ∑ j : Fin 5, p.coeff j.val • P j := by
  simp only [U, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
  rfl

theorem monomial (j : Fin 5) : U (X^j.val) = P j := by
  rw [apply_U]
  simp [coeff_X_pow,Fin.val_inj,ite_smul]

#print axioms strict
#print axioms monomial
end
end Next
