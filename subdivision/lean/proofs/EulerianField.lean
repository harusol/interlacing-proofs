import EulerianSample

noncomputable section
namespace Spline.Eulerian
open Knots Matrix

theorem translate {R : Type*} [CommRing R] (f : ℤ → R) (s : ℤ) (m : ℕ) (i : ℤ) :
    (fwdDiff (1 : ℤ))^[m] (fun x => f (x-s)) i =
      (fwdDiff (1 : ℤ))^[m] f (i-s) := by
  induction m generalizing i with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', fwdDiff, fwdDiff]
    simp only [ih, show i+1-s = i-s+1 by omega]

theorem entry (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R] (n : ℕ) (l k : ℤ) :
    Lace (ordinary R n) l k = (n.factorial : R) * data (columns R n) (lattice R) n (k-n) l := by
  suffices ∀ u (j : Fin (n+1)), Lace (ordinary R n) (block u j) k =
      (n.factorial : R) * data (columns R n) (lattice R) n (k-n) (block u j) by
    simpa only [block_eta] using this (l / (n+1 : ℕ)) (slot (n+1) l)
  intro u j
  rw [Lace_block, difference, data, normalized]
  simp only [samples, translate, show k-n-(u+1) = k-u-(↑n+1) by omega]

theorem ordinary_field (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R] (n : ℕ) :
    TN (Lace (ordinary R n)) := by
  intro m a b ha hb
  let c := fun i => b i - n
  have hc : StrictMono c := fun _ _ h => sub_lt_sub_right (hb h) _
  have he : (Lace (ordinary R n)).submatrix a b =
      (n.factorial : R) • ((data (columns R n) (lattice R) n).submatrix c a)ᵀ := by
    ext i j
    exact entry _ _ _ _
  rw [he, det_smul, det_transpose]
  exact mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (coarse_tn R n m c a hc ha)

#print axioms entry
#print axioms ordinary_field
end Spline.Eulerian
