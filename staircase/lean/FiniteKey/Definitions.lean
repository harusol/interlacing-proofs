import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Data.Real.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.Ring

/-!
A standalone finite formulation of the staircase key question.
All indices are zero-based. No other files from this project are imported.
-/
namespace Staircase
noncomputable section

abbrev Sym (n : ℕ) := Equiv.Perm (Fin n)
abbrev Letter (n : ℕ) := Fin (n-1)
abbrev Word (n : ℕ) := List (Letter n)
abbrev Poly (n : ℕ) := MvPolynomial (Fin n) ℤ

variable {n : ℕ}

def lo (i : Letter n) : Fin n := ⟨i.val,by have := i.isLt; omega⟩
def hi (i : Letter n) : Fin n := ⟨i.val+1,by have := i.isLt; omega⟩

def simple (i : Letter n) : Sym n := Equiv.swap (lo i) (hi i)

def wordPerm (a : Word n) : Sym n := (a.map simple).prod

def Shortest (w : Sym n) (a : Word n) : Prop :=
  wordPerm a = w ∧ ∀ b : Word n, wordPerm b = w → a.length ≤ b.length

def inversions (w : Sym n) : ℕ :=
  (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ w p.2 < w p.1).card

/-- One-based entries of the complement, in order of positions. -/
def complementRow (w : Sym n) : List ℕ :=
  List.ofFn fun i : Fin n => n - (w i).val

/-- Multiplication on the left swaps the values, testing their preimages. -/
def LeftStep (w g : Sym n) : Prop :=
  ∃ i : Letter n, g = simple i * w ∧ w.symm (lo i) < w.symm (hi i)

/-- Every proper nonempty initial segment has an image outside it. -/
def Indecomposable (w : Sym n) : Prop :=
  ∀ r : ℕ, 0 < r → r < n → ∃ i : Fin n, i.val < r ∧ r ≤ (w i).val

section Operators
open MvPolynomial

def reflect (i : Letter n) := rename (R := ℤ) (simple i)

lemma difference_dvd (i : Letter n) (f : Poly n) :
    X (lo i) - X (hi i) ∣ f - reflect i f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [reflect]
  | add f g hf hg =>
    rw [map_add,add_sub_add_comm]
    exact dvd_add hf hg
  | mul_X f j hf =>
    have hj : (X (lo i) - X (hi i) : Poly n) ∣ X j - X (simple i j) := by
      by_cases hx : j = lo i
      · subst j
        rw [simple,Equiv.swap_apply_left]
      by_cases hy : j = hi i
      · subst j
        rw [simple,Equiv.swap_apply_right,← neg_sub (X (lo i) : Poly n) (X (hi i))]
        exact dvd_neg.mpr (dvd_refl _)
      rw [simple,Equiv.swap_apply_of_ne_of_ne hx hy,sub_self]
      exact dvd_zero _
    rw [map_mul,reflect,rename_X]
    convert dvd_add (dvd_mul_of_dvd_left hf (X j))
      (dvd_mul_of_dvd_right hj (reflect i f)) using 1
    unfold reflect
    ring

lemma quotient (i : Letter n) (f : Poly n) :
    ∃ g : Poly n, (X (lo i) - X (hi i)) * g =
      X (lo i)*f - X (hi i)*reflect i f := by
  have h := difference_dvd i (X (lo i) * f)
  rw [map_mul,reflect,rename_X,simple,Equiv.swap_apply_left] at h
  exact ⟨h.choose,h.choose_spec.symm⟩

/-- The isobaric divided difference, taken in the ring of n variables. -/
def pi (i : Letter n) (f : Poly n) := (quotient i f).choose

theorem pi_spec (i : Letter n) (f : Poly n) :
    (X (lo i) - X (hi i)) * pi i f = X (lo i)*f - X (hi i)*reflect i f :=
  (quotient i f).choose_spec

theorem pi_unique (i : Letter n) (f g : Poly n)
    (h : (X (lo i) - X (hi i)) * g = X (lo i)*f - X (hi i)*reflect i f) :
    g = pi i f := by
  have hne : (X (lo i) - X (hi i) : Poly n) ≠ 0 := by
    apply sub_ne_zero.mpr
    intro e
    have k := congrArg Fin.val (X_injective e)
    change i.val = i.val + 1 at k
    omega
  exact mul_left_cancel₀ hne (h.trans (pi_spec i f).symm)

def staircase (n k : ℕ) : Poly n :=
  ∏ j : Fin n, X j ^ (k * (n-1-j.val))

/-- In a word [i₁,...,iᵣ] the last letter is applied first. -/
def key (a : Word n) (k : ℕ) : Poly n := a.foldr pi (staircase n k)

def count (a : Word n) (k : ℕ) : ℤ := eval (fun _ : Fin n => (1 : ℤ)) (key a k)

end Operators

/-- The specialization as a polynomial, for all shortest expressions. -/
def Counting (w : Sym n) (P : Polynomial ℝ) : Prop :=
  (∃ a, Shortest w a) ∧
    ∀ a, Shortest w a → ∀ k : ℕ, P.eval (k : ℝ) = (count a k : ℝ)

/-- Ordinary generating numerator with the actual degree of P. -/
def Numerator (w : Sym n) (f : Polynomial ℝ) : Prop :=
  ∃ P : Polynomial ℝ, Counting w P ∧
    (f : PowerSeries ℝ) =
      PowerSeries.mk (fun k => P.eval (k : ℝ)) * (1-PowerSeries.X)^(P.natDegree+1)

/-- The list enumerates the full multiset of real roots with multiplicity. -/
def ListsRoots {d : ℕ} (f : Polynomial ℝ) (a : Fin d → ℝ) : Prop :=
  f.roots = (List.ofFn a : Multiset ℝ)

/-- If the degrees differ by one, g brackets every root of f.
If they coincide, the first root is a root of f. In each case the index
set has the actual degree, so real-rootedness is part of the condition. -/
def Interlaces (f g : Polynomial ℝ) : Prop :=
  let d := f.natDegree
  (g.natDegree = d+1 ∧
    ∃ (a : Fin d → ℝ) (b : Fin (d+1) → ℝ),
      ListsRoots f a ∧ ListsRoots g b ∧
      ∀ i, b i.castSucc ≤ a i ∧ a i ≤ b i.succ) ∨
  (g.natDegree = d ∧
    ∃ (a b : Fin d → ℝ),
      ListsRoots f a ∧ ListsRoots g b ∧ (∀ i, a i ≤ b i) ∧
      ∀ i : Letter d, b (lo i) ≤ a (hi i))

def LeftInterlacing : Prop :=
  ∀ (n : ℕ) (w g : Sym n) (f h : Polynomial ℝ),
    LeftStep w g → Numerator w f → Numerator g h → Interlaces f h

end
end Staircase
