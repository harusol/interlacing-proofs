import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Tactic.Ring

/-!
Isobaric divided differences over the integers.
All labels are zero-based. The leftmost letter acts last.
-/

namespace KeyLab
noncomputable section
open MvPolynomial

abbrev Poly := MvPolynomial ℕ ℤ
abbrev s (i : ℕ) : Equiv.Perm ℕ := Equiv.swap i (i + 1)
abbrev σ (i : ℕ) := rename (R := ℤ) (s i)
abbrev shift (p : ℕ) := rename (R := ℤ) (fun j : ℕ => p + j)
abbrev atOne := eval (R := ℤ) (fun _ : ℕ => 1)
def moment (i : ℕ) (f : Poly) := atOne (pderiv i f)

@[simp] lemma s_left (i : ℕ) : s i i = i + 1 := Equiv.swap_apply_left _ _
@[simp] lemma s_right (i : ℕ) : s i (i + 1) = i := Equiv.swap_apply_right _ _
lemma s_out {i j : ℕ} (h : j ≠ i) (h' : j ≠ i + 1) : s i j = j :=
  Equiv.swap_apply_of_ne_of_ne h h'

lemma diff_ne (i : ℕ) : (X i - X (i+1) : Poly) ≠ 0 := by
  apply sub_ne_zero.mpr
  intro he
  have he' := X_injective he
  omega

lemma diff_dvd (i : ℕ) (f : Poly) : X i - X (i+1) ∣ f - σ i f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [σ]
  | add p q hp hq =>
    rw [map_add, add_sub_add_comm]
    exact dvd_add hp hq
  | mul_X p j hp =>
    have hj : (X i - X (i+1) : Poly) ∣ X j - X (s i j) := by
      by_cases hj : j = i
      · subst j
        rw [s_left]
      by_cases hj' : j = i + 1
      · subst j
        rw [s_right, ← neg_sub (X i : Poly) (X (i+1))]
        exact dvd_neg.mpr (dvd_refl _)
      rw [s_out hj hj', sub_self]
      exact dvd_zero _
    rw [map_mul, rename_X]
    convert dvd_add (dvd_mul_of_dvd_left hp (X j)) (dvd_mul_of_dvd_right hj (σ i p)) using 1
    ring

theorem quotient_exists (i : ℕ) (f : Poly) :
    ∃ g : Poly, X i * f - X (i+1) * σ i f = (X i - X (i+1)) * g := by
  have h := diff_dvd i (X i * f)
  rw [map_mul, rename_X, s_left] at h
  exact h

/-- πᵢ f = (Xᵢ f − Xᵢ₊₁ sᵢ f) / (Xᵢ − Xᵢ₊₁). -/
def D (i : ℕ) (f : Poly) : Poly := (quotient_exists i f).choose

theorem D_spec (i : ℕ) (f : Poly) :
    (X i - X (i+1)) * D i f = X i * f - X (i+1) * σ i f :=
  (quotient_exists i f).choose_spec.symm

theorem D_unique (i : ℕ) (f g : Poly)
    (h : (X i - X (i+1)) * g = X i * f - X (i+1) * σ i f) : D i f = g :=
  mul_left_cancel₀ (diff_ne i) ((D_spec i f).trans h.symm)

theorem D_mul {i : ℕ} {g : Poly} (h : σ i g = g) (f : Poly) :
    D i (g * f) = g * D i f := by
  apply D_unique
  rw [map_mul, h, mul_left_comm, D_spec]
  ring

theorem D_fixed {i : ℕ} {f : Poly} (h : σ i f = f) : D i f = f := by
  apply D_unique
  rw [h, sub_mul]

theorem σ_D (i : ℕ) (f : Poly) : σ i (D i f) = D i f := by
  have h := congrArg (σ i) (D_spec i f)
  have hss : (s i) ∘ (s i) = id := funext (fun _ => Equiv.swap_apply_self _ _ _)
  simp only [map_mul, map_sub, rename_X, s_left, s_right, rename_rename, hss,
    rename_id_apply] at h
  apply mul_left_cancel₀ (diff_ne i)
  rw [D_spec, ← neg_sub (X (i+1) : Poly) (X i), neg_mul, h, neg_sub]

@[simp] theorem D_idem (i : ℕ) (f : Poly) : D i (D i f) = D i f := D_fixed (σ_D i f)

@[simp] theorem atOne_rename (u : ℕ → ℕ) (f : Poly) :
    atOne (rename u f) = atOne f := eval_rename _ _ _

@[simp] theorem atOne_X (i : ℕ) : atOne (X i) = 1 := eval_X _

theorem moment_rename (u : ℕ → ℕ) (hu : Function.Injective u) (i : ℕ) (f : Poly) :
    moment (u i) (rename u f) = moment i f := by
  rw [moment, pderiv_rename hu, atOne_rename]
  rfl

theorem moment_mul (i : ℕ) (f g : Poly) :
    moment i (f * g) = moment i f * atOne g + atOne f * moment i g := by
  simp only [moment, pderiv_mul, map_add, map_mul]

theorem moment_pow (i : ℕ) (f : Poly) (m : ℕ) :
    moment i (f ^ m) = (m : ℤ) * (atOne f) ^ (m - 1) * moment i f := by
  simp only [moment, pderiv_pow, map_pow, map_mul, map_natCast]

/-- Differentiate the polynomial identity before evaluating.
No quotient of two zero values is introduced. -/
theorem atOne_D (i : ℕ) (f : Poly) :
    atOne (D i f) = atOne f + moment i f - moment (i+1) f := by
  have h := congrArg (moment i) (D_spec i f)
  have hs := moment_rename (s i) (s i).injective (i+1) f
  rw [s_right] at hs
  have h0 : pderiv i (X (i+1) : Poly) = 0 := pderiv_X_of_ne (by omega)
  unfold moment at *
  simp only [pderiv_mul, map_mul, map_add, map_sub, pderiv_X_self, h0, hs,
    atOne_X, one_mul, sub_self, zero_mul, add_zero,
    zero_add, sub_zero] at h
  exact h

lemma s_shift (p i : ℕ) : (s (p+i)) ∘ (fun j : ℕ => p+j) =
    (fun j : ℕ => p+j) ∘ (s i) := by
  funext j
  simp only [Function.comp_apply, s, Equiv.swap_apply_def]
  split_ifs <;> omega

lemma σ_shift (p i : ℕ) (f : Poly) :
    σ (p+i) (shift p f) = shift p (σ i f) := by
  rw [rename_rename, rename_rename, s_shift]

theorem D_shift (p i : ℕ) (f : Poly) :
    D (p+i) (shift p f) = shift p (D i f) := by
  apply D_unique
  have h := congrArg (shift p) (D_spec i f)
  simp only [map_mul, map_sub, rename_X, ← σ_shift] at h
  exact h

theorem moment_shift_lower {i p : ℕ} (hi : i < p) (f : Poly) :
    moment i (shift p f) = 0 := by
  rw [moment, pderiv_eq_zero_of_notMem_vars, map_zero]
  intro h
  obtain ⟨j, _, hj⟩ := mem_vars_rename _ _ h
  omega

theorem moment_shift (p i : ℕ) (f : Poly) :
    moment (p+i) (shift p f) = moment i f :=
  moment_rename (fun j : ℕ => p+j) (by intro a b h; exact Nat.add_left_cancel h) i f

/-- Vanishing of a partial derivative survives an operator on two other variables. -/
theorem pderiv_D_zero {i j : ℕ} {f : Poly} (hi : i ≠ j) (hi' : i ≠ j+1)
    (hf : pderiv i f = 0) : pderiv i (D j f) = 0 := by
  have h := congrArg (pderiv i) (D_spec j f)
  have hs := pderiv_rename (s j).injective i f
  rw [s_out hi hi', hf, map_zero] at hs
  simp only [pderiv_mul, map_sub, pderiv_X_of_ne hi.symm, pderiv_X_of_ne hi'.symm,
    hf, hs, zero_mul, mul_zero, add_zero, sub_zero, zero_add] at h
  exact (mul_eq_zero.mp h).resolve_left (diff_ne j)

end
end KeyLab
