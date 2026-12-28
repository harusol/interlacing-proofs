import SplineBernstein

noncomputable section
namespace Spline
open Matrix Polynomial Finset
variable {R : Type*} [CommRing R]

/-- Active terms of the cardinal formula on the open cell of offset d. -/
def active (n : ℕ) (d : ℤ) := (range (n+2)).filter (fun a : ℕ => (a : ℤ) ≤ d)

def weight (R : Type*) [CommRing R] (n a : ℕ) : R := (-1 : R)^a * (n+1).choose a

/-- Cell polynomial of n! times the order n+1 cardinal spline. -/
def cardinalCell (R : Type*) [CommRing R] (n : ℕ) (d : ℤ) : R[X] :=
  ∑ a ∈ active n d, C (weight R n a) * (C ((d-a : ℤ) : R) + X)^n

/-- Coefficients obtained from the barycentric rational series, in ordinary row order. -/
def ordinaryCoeff (R : Type*) [CommRing R] (n j : ℕ) (d : ℤ) : R :=
  ∑ a ∈ active n d, weight R n a *
    (((d-a : ℤ) : R)^j * (((d-a : ℤ) : R)+1)^(n-j))

theorem cardinal_expansion (R : Type*) [CommRing R] (n : ℕ) (d : ℤ) :
    expansion n (fun k => ordinaryCoeff R n (n-k) d) = cardinalCell R n d := by
  simp only [expansion, ordinaryCoeff, map_sum, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [← expansion_power, expansion, mul_sum]
  apply sum_congr rfl
  intro k hk
  have hkn := Nat.le_of_lt_succ (mem_range.mp hk)
  rw [Nat.sub_sub_self hkn, map_mul, mul_assoc]

def cellRow (n : ℕ) (v : ℤ) (k : ℕ) : ℤ := (n+1 : ℕ) * v + k

/-- The input specifies an expansion, not the individual coefficients. -/
def BernsteinData (n : ℕ) (A : Matrix ℤ ℤ R) : Prop :=
  ∀ v i : ℤ, expansion n (fun k => A (cellRow n v k) i) = cardinalCell R n (v-i)

theorem BernsteinData.entry [IsDomain R] [CharZero R] {n : ℕ} {A : Matrix ℤ ℤ R}
    (h : BernsteinData n A) (v i : ℤ) (k : ℕ) (hk : k ≤ n) :
    A (cellRow n v k) i = ordinaryCoeff R n (n-k) (v-i) :=
  expansion_unique n ((h v i).trans (cardinal_expansion R n (v-i)).symm) k hk

#print axioms BernsteinData.entry
end Spline
