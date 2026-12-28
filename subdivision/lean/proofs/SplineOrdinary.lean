import SplineCardinal

noncomputable section
namespace Spline
open Matrix Polynomial Finset
variable {R : Type*} [CommRing R] {n : ℕ}

/-- Coefficient form of the rational series in the ordinary barycentric formula. -/
def Ordinary (P : Fin (n+1) → R[X]) : Prop :=
  ∀ j d, (P j).coeff d = ordinaryCoeff R n j.val d

theorem Ordinary.entry {P : Fin (n+1) → R[X]} (hp : Ordinary P) (j : Fin (n+1)) (d : ℤ) :
    coeffZ (P j) d = ordinaryCoeff R n j.val d := by
  by_cases hd : d < 0
  · have hz : active n d = ∅ := by
      ext a
      simp only [active, mem_filter, notMem_empty, iff_false]
      omega
    simp [coeffZ, hd, ordinaryCoeff, hz]
  · rw [coeffZ, if_neg hd, hp, Int.toNat_of_nonneg (by omega)]

theorem reverse_block (u : ℤ) (j : Fin (n+1)) :
    (n : ℤ) - block u j = cellRow n (-u) (n-j.val) := by
  unfold cellRow block
  rw [Int.natCast_sub (by omega)]
  ring

theorem Ordinary.reverse [IsDomain R] [CharZero R] {A : Matrix ℤ ℤ R}
    {P : Fin (n+1) → R[X]} (hp : Ordinary P) (hA : BernsteinData n A) :
    Lace P = A.submatrix (fun x => (n : ℤ)-x) (fun k => -k) := by
  ext x k
  suffices ∀ u (j : Fin (n+1)), Lace P (block u j) k = A (n-block u j) (-k) by
    simpa only [block_eta, Matrix.submatrix_apply] using this (x / (n+1 : ℕ)) (slot (n+1) x)
  intro u j
  rw [Lace_block, hp.entry, reverse_block, hA.entry _ _ _ (by omega),
    Nat.sub_sub_self (by omega), show -u - -k = k-u by omega]

variable [LinearOrder R] [IsStrictOrderedRing R]

theorem Ordinary.fully {P : Fin (n+1) → R[X]} {A : Matrix ℤ ℤ R}
    (hp : Ordinary P) (hA : BernsteinData n A) (ht : TN A) : TN (Lace P) := by
  rw [hp.reverse hA]
  exact ht.reverse (fun _ _ h => by omega) (fun _ _ h => by omega)

theorem Ordinary.colored {P : Fin (n+1) → R[X]} (hp : Ordinary P)
    {r : ℕ} (hr : 0 < r) {A : Matrix ℤ ℤ R} (hA : BernsteinData n A)
    (ht : TN A) (hb : TN (Mask r (colors R r n))) :
    TN (Lace (fun j => sect r 0 (colors R r n * P j))) :=
  common_section n hr hb P (hp.fully hA ht)

#print axioms Ordinary.reverse
#print axioms Ordinary.colored
end Spline
