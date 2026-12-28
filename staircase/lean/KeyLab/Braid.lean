import KeyLab.Permutations

/-!
The 0-Hecke relations verified in the integer polynomial ring.
The three-term relation is proved by clearing the three distinct linear factors.
-/
namespace KeyLab
noncomputable section
open MvPolynomial

theorem D_add (i : ℕ) (f g : Poly) : D i (f + g) = D i f + D i g := by
  apply D_unique
  rw [mul_add, D_spec, D_spec, map_add]
  ring

theorem D_sub (i : ℕ) (f g : Poly) : D i (f - g) = D i f - D i g := by
  apply D_unique
  rw [mul_sub, D_spec, D_spec, map_sub]
  ring

theorem D_leibniz (i : ℕ) (g f : Poly) :
    D i (g * f) = σ i g * D i f + (D i g - σ i g) * f := by
  apply D_unique
  rw [mul_add, mul_left_comm _ (σ i g), D_spec, ← mul_assoc _ (_ - _) f, mul_sub _ (D i g) _,
    D_spec, map_mul]
  ring

lemma s_distant {i j : ℕ} (h : i+1 < j ∨ j+1 < i) (x : ℕ) :
    s i (s j x) = s j (s i x) := by
  by_cases hi : x = i ∨ x = i+1
  · rw [s_out (i := j) (j := x) (by omega) (by omega)]
    rcases hi with rfl | rfl
    · rw [s_left, s_out (by omega) (by omega)]
    rw [s_right, s_out (by omega) (by omega)]
  rw [s_out (i := i) (j := x) (by omega) (by omega)]
  by_cases hj : x = j ∨ x = j+1
  · rcases hj with rfl | rfl
    · rw [s_left, s_out (by omega) (by omega)]
    rw [s_right, s_out (by omega) (by omega)]
  rw [s_out (i := j) (j := x) (by omega) (by omega), s_out (by omega) (by omega)]

lemma s_braid_next (i x : ℕ) :
    s i (s (i+1) (s i x)) = s (i+1) (s i (s (i+1) x)) := by
  by_cases h : x = i ∨ x = i+1 ∨ x = i+2
  · rcases h with h | h | h <;> subst x <;>
      simp only [s_left, s_right, s_out (i := i) (j := i+2) (by omega) (by omega),
        s_out (i := i+1) (j := i) (by omega) (by omega)]
  have hi : s i x = x := s_out (by omega) (by omega)
  have hj : s (i+1) x = x := s_out (by omega) (by omega)
  simp only [hi, hj]

theorem σ_D_distant {i j : ℕ} (h : i+1 < j ∨ j+1 < i) (f : Poly) :
    σ i (D j f) = D j (σ i f) := by
  have hc : σ i (σ j f) = σ j (σ i f) := by
    rw [rename_rename, rename_rename]
    exact congrArg (fun u : ℕ → ℕ => rename u f) (funext (s_distant h))
  symm
  apply D_unique
  have hm := congrArg (σ i) (D_spec j f)
  rw [map_mul, map_sub, map_sub, map_mul, map_mul, hc, rename_X, rename_X,
    s_out (j := j) (by omega) (by omega), s_out (j := j+1) (by omega) (by omega)] at hm
  exact hm

theorem D_distant {i j : ℕ} (h : i+1 < j ∨ j+1 < i) (f : Poly) :
    D i (D j f) = D j (D i f) := by
  have hj : σ i (X j) = X j := by rw [rename_X, s_out (by omega) (by omega)]
  have hj' : σ i (X (j+1)) = X (j+1) := by rw [rename_X, s_out (by omega) (by omega)]
  have hd : σ i (X j - X (j+1)) = X j - X (j+1) := by rw [map_sub, hj, hj']
  apply mul_left_cancel₀ (diff_ne j)
  rw [← D_mul hd, D_spec j f, D_sub, D_mul hj, D_mul hj', D_spec,
    σ_D_distant (Or.symm h)]

/-- First reduction of each side to one unevaluated operator per term. -/
private lemma left_triple {x y z a b c p q r : Poly}
    (ha : (x-y)*a = x*b-y*c)
    (hb : (y-z)*b = y*p-z*q)
    (hc : (x-z)*c = x*p-z*r) :
    (x-y)*(x-z)*(y-z)*a =
      x*y*((x-y)*p) - x*z*((x-z)*q) + y*z*((y-z)*r) := by
  calc
    _ = (x-z)*(y-z)*((x-y)*a) := by ring
    _ = x*(x-z)*((y-z)*b) - y*(y-z)*((x-z)*c) := by rw [ha]; ring
    _ = _ := by rw [hb, hc]; ring

private lemma right_triple {x y z a b c p q r : Poly}
    (ha : (y-z)*a = y*b-z*c)
    (hb : (x-y)*b = x*p-y*q)
    (hc : (x-z)*c = x*p-z*r) :
    (x-y)*(x-z)*(y-z)*a =
      x^2*((y-z)*p) - y^2*((x-z)*q) + z^2*((x-y)*r) := by
  calc
    _ = (x-y)*(x-z)*((y-z)*a) := by ring
    _ = y*(x-z)*((x-y)*b) - z*(x-y)*((x-z)*c) := by rw [ha]; ring
    _ = _ := by rw [hb, hc]; ring

theorem D_braid_next (i : ℕ) (f : Poly) :
    D i (D (i+1) (D i f)) = D (i+1) (D i (D (i+1) f)) := by
  have h₀ : s i (i+2) = i+2 := s_out (by omega) (by omega)
  have h₂ : s (i+1) i = i := s_out (by omega) (by omega)
  have h₀₂ : (X i - X (i+2) : Poly) ≠ 0 :=
    sub_ne_zero.mpr (X_injective.ne (by omega))
  have hb : σ i (σ (i+1) (σ i f)) = σ (i+1) (σ i (σ (i+1) f)) := by
    simp only [rename_rename]
    exact congrArg (fun u : ℕ → ℕ => rename u f) (funext (s_braid_next i))
  have hs (g : Poly) := congrArg (σ i) (D_spec (i+1) g)
  have ht (g : Poly) := congrArg (σ (i+1)) (D_spec i g)
  simp only [map_mul, map_sub, rename_X, s_left, s_right, h₀, h₂] at hs ht
  have hst := congrArg (σ i) (ht f)
  have hts := congrArg (σ (i+1)) (hs f)
  simp only [map_mul, map_sub, rename_X, s_left, s_right, h₀, h₂] at hst hts
  have hl := hs (D i f)
  have hr := ht (D (i+1) f)
  rw [σ_D] at hl hr
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (diff_ne i) h₀₂) (diff_ne (i+1)))
  rw [left_triple (D_spec i _) (D_spec (i+1) _) hl,
    right_triple (D_spec (i+1) _) (D_spec i _) hr, D_spec i f, D_spec (i+1) f,
    ht f, hs f, hst, hts, hb]
  ring

theorem D_braid {i j : ℕ} (h : i+1 = j ∨ j+1 = i) (f : Poly) :
    D i (D j (D i f)) = D j (D i (D j f)) := by
  rcases h with rfl | rfl
  · exact D_braid_next _ _
  exact (D_braid_next _ _).symm

end
end KeyLab
