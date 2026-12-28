import Roots29.Recover
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas

/-!
Exact rational sign certificates. Each successful interval test yields a
root strictly between two negative sample points. The first right endpoint
is allowed to be zero.
-/
namespace KeyLab.Full
noncomputable section
open Polynomial Sparse Kernel

def Positive (h : Coefs) := h.all (fun c => decide (0 < c)) = true

def location (x : Point) : ℝ := -(x.1 : ℝ) / x.2

lemma location_nonpos (x : Point) : location x ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

lemma components_cons (p q : ℕ) (c : ℤ) (h : Coefs) :
    components p q (c::h) =
      (c.natAbs*(components p q h).2.2 + p*(components p q h).2.1,
       p*(components p q h).1,q*(components p q h).2.2) := rfl

lemma components_power (p q : ℕ) (h : Coefs) :
    (components p q h).2.2 = q ^ h.length := by
  induction h with
  | nil => rfl
  | cons c h ih => rw [components_cons,List.length_cons,pow_succ',← ih]

private lemma horner_relation {a b c p q r x v : ℝ}
    (hi : (a-b)*q = r*v) (hx : x*q = -p) :
    (c*r+p*b-p*a)*q = (q*r)*(c+x*v) := by
  calc
    _ = c*r*q - p*((a-b)*q) := by ring
    _ = c*r*q + (x*q)*(r*v) := by rw [hi,hx]; ring
    _ = _ := by ring

/-- The even and odd accumulators give an ordinary real evaluation after
multiplication by a positive scalar. -/
theorem components_eval (p q : ℕ) {x : ℝ} (hx : x*q = -(p : ℝ))
    {h : Coefs} (hh : Positive h) :
    (((components p q h).1 : ℝ) - (components p q h).2.1) * q =
      ((components p q h).2.2 : ℝ) * (poly h).eval x := by
  induction h with
  | nil => simp [components,poly]
  | cons c h ih =>
    change (decide (0 < c) && h.all _) = true at hh
    rcases Bool.and_eq_true_iff.mp hh with ⟨hc,ht⟩
    have hpos : 0 < c := of_decide_eq_true hc
    have he : (c.natAbs : ℝ) = c := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_pos hpos]
    rw [components_cons,poly,eval_add,eval_C,eval_mul,eval_X]
    simp only [Nat.cast_add,Nat.cast_mul,he]
    exact horner_relation (ih ht) hx

theorem sign_spec {h : Coefs} (hh : Positive h) (x : Point) (hp : 0 < x.2) :
    ∃ k : ℝ, 0 < k ∧ (signedAt h x : ℝ) = k * (poly h).eval (location x) := by
  have hq : 0 < (x.2 : ℝ) := by exact_mod_cast hp
  have hx : location x * x.2 = -(x.1 : ℝ) := div_mul_cancel₀ _ hq.ne'
  have he := components_eval _ _ hx hh
  refine ⟨((components x.1 x.2 h).2.2 : ℝ) / x.2,?_,?_⟩
  · rw [components_power, Nat.cast_pow]
    exact div_pos (pow_pos hq _) hq
  simp only [signedAt,forceN_eq,Int.cast_sub,Int.cast_natCast]
  rw [div_mul_eq_mul_div]
  exact (eq_div_iff hq.ne').mpr he

private lemma negative_product {k v : ℝ} (h : 0 < k) : k*v < 0 ↔ v < 0 := by
  constructor
  · intro hn
    exact lt_of_not_ge (fun hv => hn.not_ge (mul_nonneg h.le hv))
  exact mul_neg_of_pos_of_neg h

theorem interval_root {h : Coefs} (hh : Positive h) {x y : Point}
    (hi : interval h x y = true) :
    ∃ z : ℝ, location y < z ∧ z < location x ∧ (poly h).eval z = 0 := by
  simp only [interval,opposite,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hi
  obtain ⟨⟨⟨hx,hy⟩,hxy⟩,hs⟩ := hi
  have hx' : 0 < (x.2 : ℝ) := by exact_mod_cast hx
  have hy' : 0 < (y.2 : ℝ) := by exact_mod_cast hy
  have ho : location y < location x := by
    rw [location,location,div_lt_div_iff₀ hy' hx',neg_mul,neg_mul,neg_lt_neg_iff]
    exact_mod_cast hxy
  obtain ⟨u,hu,he⟩ := sign_spec hh x hx
  obtain ⟨v,hv,hf⟩ := sign_spec hh y hy
  have hc : ContinuousOn (fun z => (poly h).eval z) (Set.Icc (location y) (location x)) :=
    (poly h).continuous.continuousOn
  rcases hs with ⟨hl,hr⟩ | ⟨hl,hr⟩
  · have hl' : (signedAt h x : ℝ) < 0 := by exact_mod_cast hl
    have hr' : 0 < (signedAt h y : ℝ) := by exact_mod_cast hr
    rw [he, negative_product hu] at hl'
    rw [hf, mul_pos_iff_of_pos_left hv] at hr'
    obtain ⟨z,⟨hz,hz'⟩,heq⟩ := intermediate_value_Ioo' ho.le hc (b := location x)
      (show (0 : ℝ) ∈ Set.Ioo ((poly h).eval (location x)) ((poly h).eval (location y))
        from ⟨hl',hr'⟩)
    exact ⟨z,hz,hz',heq⟩
  have hl' : (signedAt h y : ℝ) < 0 := by exact_mod_cast hl
  have hr' : 0 < (signedAt h x : ℝ) := by exact_mod_cast hr
  rw [hf, negative_product hv] at hl'
  rw [he, mul_pos_iff_of_pos_left hu] at hr'
  obtain ⟨z,⟨hz,hz'⟩,heq⟩ := intermediate_value_Ioo ho.le hc
    (show (0 : ℝ) ∈ Set.Ioo ((poly h).eval (location y)) ((poly h).eval (location x))
      from ⟨hl',hr'⟩)
  exact ⟨z,hz,hz',heq⟩

end
end KeyLab.Full
