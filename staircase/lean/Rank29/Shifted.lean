import Rank29.Linear

/-!
The translated Demazure operators Tᵢ are conjugates of the original Dᵢ.
This both gives the braid relations and removes division by Xᵢ from the
description Tᵢ f = Dᵢ ((1-Xᵢ⁻¹) f) on inputs divisible by Xᵢ.
-/
namespace KeyLab.Sparse
noncomputable section
open MvPolynomial Kernel

def translate (a : ℤ) : Poly →ₐ[ℤ] Poly :=
  aeval (fun i : ℕ => X i + C a)

@[simp] lemma translate_X (a : ℤ) (i : ℕ) :
    translate a (X i) = X i + C a := aeval_X _ _

@[simp] lemma translate_C (a c : ℤ) :
    translate a (C c) = C c := aeval_C _ _

lemma translate_inv (a : ℤ) (f : Poly) :
    translate (-a) (translate a f) = f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg]
  | mul_X f j hf => simp [hf]

lemma translate_swap (a : ℤ) (i : ℕ) (f : Poly) :
    translate a (σ i f) = σ i (translate a f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [σ]
  | add f g hf hg => rw [map_add, map_add, map_add, map_add, hf, hg]
  | mul_X f j hf => simp only [map_mul, rename_X, translate_X, map_add, rename_C, hf]

def Tact (a : Word) (f : Poly) : Poly := translate (-1) (act a (translate 1 f))
def T (i : ℕ) := Tact [i]

@[simp] lemma Tact_nil (f : Poly) : Tact [] f = f := translate_inv 1 f

theorem Tact_append (a b : Word) (f : Poly) :
    Tact (a ++ b) f = Tact a (Tact b f) := by
  have ht (g : Poly) : translate 1 (translate (-1) g) = g := by
    simpa using translate_inv (-1) g
  rw [Tact, Tact, Tact, ht, act_append]

theorem Tact_cons (i : ℕ) (w : Word) (f : Poly) :
    Tact (i::w) f = T i (Tact w f) := Tact_append [i] w f

theorem Tact_unique {a b : Word} (ha : Reduced a) (hb : Reduced b)
    (hp : perm a = perm b) (f : Poly) : Tact a f = Tact b f := by
  rw [Tact, Tact, act_unique ha hb hp]

theorem T_spec (i : ℕ) (f : Poly) :
    (X i - X (i+1)) * T i f =
      (X i - 1) * f - (X (i+1) - 1) * σ i f := by
  have he := congrArg (translate (-1)) (D_spec i (translate 1 f))
  rw [map_mul, map_sub, translate_X, translate_X, add_sub_add_right_eq_sub,
    map_sub, map_mul, map_mul, translate_X, translate_X, translate_swap,
    translate_inv, map_neg, map_one, ← sub_eq_add_neg, ← sub_eq_add_neg] at he
  exact he

theorem T_fixed {i : ℕ} {f : Poly} (hs : σ i f = f) : T i f = f := by
  apply mul_left_cancel₀ (diff_ne i)
  rw [T_spec, hs]
  ring

theorem T_mul {i : ℕ} {g : Poly} (hs : σ i g = g) (f : Poly) :
    T i (g*f) = g * T i f := by
  apply mul_left_cancel₀ (diff_ne i)
  rw [T_spec, mul_left_comm (X i - X (i+1)) g, T_spec, map_mul, hs]
  ring

theorem Tact_mul (b : Word) {g : Poly} (hs : ∀ i ∈ b, σ i g = g) (f : Poly) :
    Tact b (g*f) = g * Tact b f := by
  induction b with
  | nil => simp
  | cons i b ih =>
    rw [Tact_cons, Tact_cons, ih (fun j hj => hs j (List.mem_cons_of_mem _ hj)),
      T_mul (hs i (List.mem_cons_self ..))]

theorem Tact_fixed (b : Word) {f : Poly} (hs : ∀ i ∈ b, σ i f = f) :
    Tact b f = f := by
  induction b with
  | nil => simp
  | cons i b ih =>
    rw [Tact_cons, ih (fun j hj => hs j (List.mem_cons_of_mem _ hj)),
      T_fixed (hs i (List.mem_cons_self ..))]

/-- The cross-multiplied identity works over ordinary polynomials. -/
theorem T_eq_D {i : ℕ} {f g : Poly} (h : X i * g = (X i - 1) * f) :
    T i f = D i g := by
  have ht := congrArg (σ i) h
  rw [map_mul, map_mul, map_sub, map_one, rename_X, s_left] at ht
  apply mul_left_cancel₀ (diff_ne i)
  rw [T_spec, D_spec, h, ht]

def Tmap (i : ℕ) : Poly →+ Poly where
  toFun := T i
  map_zero' := by
    apply mul_left_cancel₀ (diff_ne i)
    simp [T_spec]
  map_add' f g := by
    apply mul_left_cancel₀ (diff_ne i)
    rw [mul_add, T_spec, T_spec, T_spec, map_add]
    ring

lemma atom_inc {n p i : ℕ} (hi : i+1 < n) (hp : 15 ≤ p)
    {h : ℕ} (hh : digit h i < 15) :
    X i * atom n p (inc h i) = atom n p h := by
  rw [inc, atom_change hi p h (by omega : digit h i+1 < 16) (digit_lt h _), atom_split hi p h,
    xy, xy, show p-digit h i = p-(digit h i+1)+1 by omega, pow_succ]
  ring

lemma T_atom {n p i : ℕ} (hi : i+1 < n) (hp : 15 ≤ p)
    {h : ℕ} (hh : digit h i < 15) :
    T i (atom n p h) = update i (atom n p) h := by
  have hx : X i * (atom n p h - atom n p (inc h i)) = (X i - 1) * atom n p h := by
    rw [mul_sub, atom_inc hi hp hh]
    ring
  rw [T_eq_D hx, D_sub, step_atom hi hp, step_atom hi hp, update]

theorem verify_step {n p i : ℕ} (hi : i+1 < n) (hp : 15 ≤ p) {x y : Tape}
    (ok : verify i x y = true) :
    T i (lin (atom n p) x) = lin (atom n p) y := by
  change Tmap i _ = _
  rw [lin_map, ← verify_eq ok, ← fold_unpack, ← fold_unpack, fold, fold]
  congr 1
  apply List.map_congr_left
  intro e he
  have safeX : safe i x = true := (Bool.and_eq_true_iff.mp ok).1
  have hd : digit e.1 i < 15 := of_decide_eq_true (List.all_eq_true.mp safeX _ he)
  exact congrArg (e.2 • ·) (T_atom hi hp hd)

end
end KeyLab.Sparse
