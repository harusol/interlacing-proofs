import CombineBasis

namespace Combine
open Polynomial LaceMinor
noncomputable section

/-- A refined i-face with minimal carrier of size s requires i ≤ s.
Only the finite square through rank n is needed. -/
def Tri (A : Counts) (n : ℕ) : Prop := ∀ i ≤ n, ∀ s < i, A s i = 0

/-- Count each refined face at its minimal carrier. -/
def refineF (A : Counts) (m : ℕ) (f : ℕ → ℤ) (i : ℕ) : ℤ :=
  ∑ s ∈ Finset.range (m+1), f s * A s i

def imageH (A : Counts) (m : ℕ) (f : ℕ → ℤ) := sumH m (refineF A m f)

def row (A : Counts) (m j : ℕ) := imageH A m (pre m j)

theorem imageH_add (A : Counts) (m : ℕ) (f g : ℕ → ℤ) :
    imageH A m (f+g) = imageH A m f + imageH A m g := by
  unfold imageH
  rw [← sumH_add]
  congr 1
  funext i
  simp only [Pi.add_apply, refineF, add_mul, Finset.sum_add_distrib]

theorem raise_image {A : Counts} {n m : ℕ} (ht : Tri A n) (hm : m+1 ≤ n)
    (f : ℕ → ℤ) (hf : f (m+1) = 0) :
    imageH A (m+1) f = (1-X) * imageH A m f := by
  have eq : refineF A (m+1) f = refineF A m f := by
    funext i
    simp only [refineF, Finset.sum_range_succ, hf, zero_mul, add_zero]
  unfold imageH
  rw [eq]
  apply raiseH
  apply Finset.sum_eq_zero
  intro s hs
  rw [ht _ hm _ (Finset.mem_range.mp hs), mul_zero]

theorem diff {A : Counts} {n m j : ℕ} (ht : Tri A n) (hm : m ≤ n) (hj : j < m) :
    row A m (j+1) - row A m j = (X-1) * row A (m-1) j := by
  cases m with
  | zero => omega
  | succ m =>
    unfold row
    rw [pascal (Nat.le_of_lt_succ hj), imageH_add, raise_image ht hm (pre m j)
      (pre_above (Nat.le_of_lt_succ hj) (Nat.lt_succ_self m)), Nat.add_sub_cancel]
    ring

/-- Restriction to an m-vertex simplex is the disjoint union over its
original subfaces. Only indices at most m are used. -/
def Totals (A : Counts) (F : ℕ → List ℤ) (n : ℕ) : Prop :=
  ∀ m ≤ n, ∀ i ≤ m, (F m)[i]?.getD 0 =
    ∑ s ∈ Finset.range (m+1), (m.choose s : ℤ) * A s i

theorem start {A : Counts} {F : ℕ → List ℤ} {n m : ℕ} (hf : Totals A F n) (hm : m ≤ n) :
    row A m 0 = hPoly m (F m) := by
  rw [← sumH_list]
  apply sumH_congr
  intro i hi
  simpa only [refineF, pre, Nat.zero_le, if_true, Nat.sub_zero] using (hf m hm i hi).symm

theorem not_TN {A : Counts} (ht : Tri A 4) (hf : Totals A faces 4) :
    ¬ TN (lace (fun j => row A 4 j.val)) :=
  not_TN_of_recurrence (row A) (fun _ hm => start hf hm) (fun _ hm _ hj => diff ht hm hj)

#print axioms not_TN
end
end Combine
