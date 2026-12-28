import Roots29.WeightBound

/-!
A coefficient list is represented by an ordinary polynomial over the reals.
The integer Horner result agrees with evaluation. All arithmetic certificates
use this interface, including the high-radix identity.
-/
namespace KeyLab.Full
noncomputable section
open Polynomial Finset Sparse Kernel

def poly : Coefs → ℝ[X]
  | [] => 0
  | c::cs => C (c : ℝ) + X * poly cs

lemma item_zero {M : Type} (c : M) (cs : List M) (z : M) :
    item (c::cs) 0 z = c := rfl

lemma item_succ {M : Type} (c : M) (cs : List M) (i : ℕ) (z : M) :
    item (c::cs) (i+1) z = item cs i z := rfl

lemma item_nil {M : Type} (z : M) (i : ℕ) : item [] i z = z := rfl

lemma item_ge {M : Type} (cs : List M) {i : ℕ} (z : M) (hi : cs.length ≤ i) :
    item cs i z = z := by
  induction cs generalizing i with
  | nil => rfl
  | cons c cs ih =>
    cases i with
    | zero => simp at hi
    | succ i => exact ih (by simpa using hi)

theorem poly_coeff (a : Coefs) (i : ℕ) :
    (poly a).coeff i = ((item a i 0 : ℤ) : ℝ) := by
  induction a generalizing i with
  | nil => simp [poly,item_nil]
  | cons c cs ih =>
    cases i with
    | zero => simp [poly,item_zero]
    | succ i => rw [poly,coeff_add,coeff_C_succ,zero_add,coeff_X_mul,item_succ,ih]

theorem poly_eval (a : Coefs) (x : ℕ) :
    (poly a).eval (x : ℝ) = (horner x a : ℝ) := by
  induction a with
  | nil => simp [poly,horner]
  | cons c cs ih =>
    change _ = ((c + (x : ℤ)*horner x cs : ℤ) : ℝ)
    rw [poly,eval_add,eval_mul,eval_C,eval_X,ih,Int.cast_add,Int.cast_mul,Int.cast_natCast]

lemma bounded_item {a : Coefs} {b : ℕ} (h : bounded a b = true) (i : ℕ) :
    (item a i 0).natAbs ≤ b := by
  induction a generalizing i with
  | nil => simp [item_nil]
  | cons c cs ih =>
    change (decide (c.natAbs ≤ b) && bounded cs b) = true at h
    rcases Bool.and_eq_true_iff.mp h with ⟨hc,ht⟩
    cases i with
    | zero => exact of_decide_eq_true hc
    | succ i => exact ih ht i

theorem poly_small {a : Coefs} {b : ℕ} (h : bounded a b = true) :
    Small (poly a) b := by
  intro i
  refine ⟨item a i 0,poly_coeff a i,?_⟩
  rw [← Int.natCast_natAbs]
  exact_mod_cast bounded_item h i

lemma horner_cons (x : ℕ) (c : ℤ) (a : Coefs) :
    horner x (c::a) = c + (x : ℤ) * horner x a := rfl

lemma horner_plus (x : ℕ) (a b : Coefs) :
    horner x (plus a b) = horner x a + horner x b := by
  induction a generalizing b with
  | nil => change horner x b = 0 + _; rw [zero_add]
  | cons c a ih =>
    cases b with
    | nil => change horner x (c::a) = _ + 0; rw [add_zero]
    | cons d b =>
      change horner x ((c+d)::plus a b) = _
      rw [horner_cons,horner_cons,horner_cons,ih]
      ring

lemma horner_pad (x n : ℕ) (a : Coefs) :
    horner x (List.replicate n (0 : ℤ) ++ a) = (x : ℤ)^n * horner x a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, horner_cons, zero_add, ih, pow_succ', mul_assoc]

lemma horner_mul (x : ℕ) (r : ℤ) (a : Coefs) :
    horner x (a.map (fun z => r*z)) = r * horner x a := by
  induction a with
  | nil => change 0 = r*0; rw [mul_zero]
  | cons c cs ih =>
    rw [List.map_cons,horner_cons,horner_cons,ih]
    ring

theorem packed_join {x y : Tape} {a b : Coefs} (hx : packed x a) (hy : packed y b) :
    packed (.join x y) (plus a b) := by
  unfold packed at *
  have hj : exactSample (.join x y) 29 radix =
      exactSample x 29 radix + exactSample y 29 radix := rfl
  rw [hj,hx,hy,horner_plus,mul_add]

theorem packed_eq {x : Tape} {a : Coefs} (hx : packed x a) :
    exactSample x 29 radix = horner radix (original a) := by
  rw [original, horner_pad, horner_mul, ← mul_assoc, ← Nat.cast_pow]
  exact hx

theorem full_identity {t : Tape} {a : Coefs} (ht : mass t * 44^406 ≤ cap)
    (ha : bounded (original a) cap = true) (hp : packed t a) :
    lin (weightPoly 29) t = poly (original a) := by
  refine Small.unique_eval (small_at_rank ht) (poly_small ha) (n := radix) ?_ ?_
  · decide +kernel
  rw [Int.cast_natCast, Sparse.weight_eval, poly_eval, packed_eq hp]

end
end KeyLab.Full
