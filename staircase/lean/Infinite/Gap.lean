import KeyLab.Obstruction
import Mathlib.Tactic.GCongr

/-!
All variables below are unnormalised integers. The same positive factor
multiplies all six samples, so the sign of the homogeneous obstruction is
unchanged. Only coarse geometric growth is needed.
-/
namespace KeyLab.Unbounded

theorem gap_bound {f g : Triple} {p x y z : ℤ}
    (hp : 0 < p) (hx : 0 < x) (hy : 0 < y) (hxz : x ≤ z)
    (hg : (2 : ℤ)^24 * p^2 * x * z ≤ y^2)
    (ha : 0 < f.a) (hc : 0 < g.a) (hd : 0 < g.b)
    (hle : f.a ≤ 2*x) (hle' : g.a ≤ 2*x)
    (h₃ : |f.c| ≤ 256*z) (h₃' : |g.c| ≤ 256*z)
    (hsep : x*y < p * (f.b*g.a - g.b*f.a)) :
    0 < gap f g := by
  have hz := hx.trans_le hxz
  have main : (2 : ℤ)^24 * x^3 * z < (f.b*g.a - g.b*f.a)^2 := by
    apply lt_of_mul_lt_mul_left _ (sq_nonneg p)
    calc
      _ = x^2 * (2^24 * p^2 * x * z) := by ring
      _ ≤ x^2 * y^2 := mul_le_mul_of_nonneg_left hg (sq_nonneg x)
      _ = (x*y)^2 := by ring
      _ < (p * (f.b*g.a - g.b*f.a))^2 :=
        pow_lt_pow_left₀ hsep (mul_nonneg hx.le hy.le) (by decide)
      _ = _ := by ring
  have bound {a b c : ℤ} (a₀ : 0 < a) (b₀ : 0 < b)
      (a₁ : a ≤ 2*x) (b₁ : b ≤ 2*x) (hc : |c| ≤ 256*z) :
      2*a*c*b^2 ≤ 4096*x^3*z := by
    calc
      _ ≤ 2*a*|c| * b^2 := by gcongr; exact le_abs_self c
      _ ≤ 2*(2*x)*(256*z)*(2*x)^2 := by gcongr
      _ = _ := by ring
  have h₁ := bound ha hc hle hle' h₃
  have h₂ := bound hc ha hle' hle (c := -g.c) (by rwa [abs_neg])
  have h₄ : f.a^2 * g.a^2 ≤ 16*x^3*z := by
    calc
      _ ≤ (2*x)^2 * (2*x)^2 := by gcongr
      _ = 16*x^3*x := by ring
      _ ≤ _ := by gcongr
  have h₅ : 0 ≤ (f.b*g.a - g.b*f.a) * (g.b*f.a) := by
    apply mul_nonneg _ (mul_pos hd ha).le
    exact (pos_of_mul_pos_right ((mul_pos hx hy).trans hsep) hp.le).le
  unfold gap Triple.score Triple.weight
  nlinarith only [main,h₁,h₂,h₄,h₅,mul_nonneg (pow_nonneg hx.le 3) hz.le]

end KeyLab.Unbounded
