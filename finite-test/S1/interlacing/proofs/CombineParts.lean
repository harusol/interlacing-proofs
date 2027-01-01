import CombineBoundary
import Mathlib.Data.List.Sublists

namespace Combine
open Polynomial LaceMinor
noncomputable section

variable {α β : Type}

def vector (l : List (List α)) (i : ℕ) : ℤ := l.countP (fun f => f.length == i)

theorem count_parts (A : Counts) (m : ℕ) (old : List (List α))
    (parts : List α → List (List β))
    (small : ∀ a ∈ old, a.length ≤ m)
    (matchCount : ∀ a ∈ old, ∀ i ≤ m, vector (parts a) i = A a.length i)
    (i : ℕ) (hi : i ≤ m) :
    vector (old.flatMap parts) i = refineF A m (vector old) i := by
  induction old with
  | nil => simp [vector, refineF]
  | cons a old ih =>
    have ha := Nat.lt_succ_of_le (small a (by simp))
    have e := matchCount a (by simp) i hi
    specialize ih (fun b h => small b (by simp [h])) (fun b h => matchCount b (by simp [h]))
    unfold vector refineF at *
    simp only [List.flatMap_cons, List.countP_append, Nat.cast_add, e, ih, List.countP_cons,
      beq_iff_eq, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, add_mul, ite_mul, one_mul, zero_mul,
      Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_range, if_pos ha]
    rw [add_comm]

theorem subdivision (A : Counts) (m : ℕ) (old : List (List α)) (new : List (List β))
    (parts : List α → List (List β)) (small : ∀ a ∈ old, a.length ≤ m)
    (partition : new.Perm (old.flatMap parts))
    (matchCount : ∀ a ∈ old, ∀ i ≤ m, vector (parts a) i = A a.length i) :
    sumH m (vector new) = transform A m (sumH m (vector old)) := by
  rw [law]
  apply sumH_congr
  intro i hi
  unfold vector
  rw [List.Perm.countP_eq _ partition]
  exact count_parts A m old parts small matchCount i hi

theorem simplex_vector (s : List α) (i : ℕ) : vector s.sublists i = s.length.choose i := by
  unfold vector
  rw [List.Perm.countP_eq _ (List.sublists_perm_sublists' s)]
  congr 1
  induction s generalizing i with
  | nil => cases i <;> simp
  | cons a s ih =>
    rw [List.sublists'_cons, List.countP_append, List.countP_map, List.length_cons]
    cases i with
    | zero => simp [Function.comp_def, ih]
    | succ i => simp [Function.comp_def, ih, Nat.choose_succ_succ, add_comm]

theorem totals_from_partition (A : Counts) (F : ℕ → List ℤ) (n : ℕ)
    (rep : ℕ → List α) (new : ℕ → List (List β)) (parts : List α → List (List β))
    (size : ∀ m ≤ n, (rep m).length = m)
    (count : ∀ m ≤ n, ∀ i ≤ m, (F m)[i]?.getD 0 = vector (new m) i)
    (part : ∀ m ≤ n, (new m).Perm ((rep m).sublists.flatMap parts))
    (uniform : ∀ m ≤ n, ∀ a ∈ (rep m).sublists, ∀ i ≤ m, vector (parts a) i = A a.length i) :
    Totals A F n := by
  intro m hm i hi
  have hs : ∀ a ∈ (rep m).sublists, a.length ≤ m := fun a ha =>
    (List.mem_sublists.mp ha).length_le.trans (size m hm).le
  have h : vector (new m) i = vector ((rep m).sublists.flatMap parts) i :=
    congrArg Int.ofNat (List.Perm.countP_eq _ (part m hm))
  rw [count m hm i hi, h, count_parts A m _ _ hs (uniform m hm) _ hi]
  simp only [refineF, simplex_vector, size m hm]

#print axioms totals_from_partition
#print axioms subdivision
end
end Combine
