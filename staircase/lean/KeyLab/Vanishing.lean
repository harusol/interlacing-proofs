import KeyLab.Reduced

/-!
Vanishing at the all-ones point. The inductive predicate records a sufficient
factorization as a sum of products of at least d vanishing factors.
-/

namespace KeyLab
noncomputable section
open MvPolynomial Finset

def J (a : Word) (f : Poly) : ℤ := atOne (act a f)

theorem act_add (a : Word) (f g : Poly) : act a (f+g) = act a f + act a g := by
  induction a <;> simp only [act, D_add, *]

theorem act_sub (a : Word) (f g : Poly) : act a (f-g) = act a f - act a g := by
  induction a <;> simp only [act, D_sub, *]

theorem J_add (a : Word) (f g : Poly) : J a (f+g) = J a f + J a g := by
  rw [J, act_add, map_add]; rfl

theorem J_sub (a : Word) (f g : Poly) : J a (f-g) = J a f - J a g := by
  rw [J, act_sub, map_sub]; rfl

theorem J_C_mul (a : Word) (x : ℤ) (f : Poly) : J a (C x * f) = x * J a f := by
  rw [J, act_mul a (g := C x) (fun i _ => rename_C _ _), map_mul, eval_C]
  rfl

theorem J_append (a b : Word) (f : Poly) : J (a++b) f = J a (act b f) := by
  rw [J, act_append]; rfl

inductive Van : ℕ → Poly → Prop
  | zero (f : Poly) : Van 0 f
  | mul {n : ℕ} {f g : Poly} (hf : atOne f = 0) (hg : Van n g) : Van (n+1) (f*g)
  | add {n : ℕ} {f g : Poly} (hf : Van n f) (hg : Van n g) : Van n (f+g)

theorem Van.atOne_zero {n : ℕ} {f : Poly} (h : Van n f) (hn : 0 < n) :
    atOne f = 0 := by
  induction h with
  | zero => omega
  | mul hf _ _ => rw [map_mul, hf, zero_mul]
  | add _ _ ih ih' => rw [map_add, ih hn, ih' hn, zero_add]

theorem Van.mul_left {n : ℕ} {f : Poly} (h : Van n f) (g : Poly) : Van n (g*f) := by
  induction h with
  | zero => exact .zero _
  | mul hf h _ =>
    rw [← mul_assoc]
    exact .mul (by rw [map_mul, hf, mul_zero]) h
  | add _ _ ih ih' =>
    rw [mul_add]
    exact .add ih ih'

theorem Van.pow {f : Poly} (hf : atOne f = 0) (d : ℕ) : Van d (f^d) := by
  induction d with
  | zero => exact .zero _
  | succ d ih => rw [pow_succ']; exact .mul hf ih

theorem Van.step {n : ℕ} {f : Poly} (h : Van n f) (i : ℕ) : Van (n-1) (D i f) := by
  induction h with
  | zero => exact .zero _
  | @mul n g f hg hf ih =>
    rw [D_leibniz]
    refine .add ?_ (hf.mul_left _)
    cases n with
    | zero => exact .zero _
    | succ n => exact .mul ((atOne_rename _ _).trans hg) ih
  | add _ _ ih ih' =>
    rw [D_add]
    exact .add ih ih'

theorem Van.act {n : ℕ} {f : Poly} (h : Van n f) (a : Word) :
    Van (n-a.length) (KeyLab.act a f) := by
  induction a with
  | nil => exact h
  | cons i a ih =>
    rw [List.length_cons, ← Nat.sub_sub]
    exact ih.step _

theorem Van.J_zero {n : ℕ} {f : Poly} (h : Van n f) {a : Word} (ha : a.length < n) :
    J a f = 0 := (h.act a).atOne_zero (by omega)

theorem Van.extract {n : ℕ} {f : Poly} (h : Van n f) {a : Word} (ha : a.length ≤ n)
    (g : Poly) : J a (g*f) = atOne g * J a f := by
  have hv : Van (n+1) ((g - C (atOne g)) * f) :=
    .mul (by rw [map_sub, eval_C, sub_self]) h
  have he := hv.J_zero (Nat.lt_succ_of_le ha)
  rw [sub_mul, J_sub, J_C_mul, sub_eq_zero] at he
  exact he

/-- The staircase monomial with exponent multiplier one, minus its value at 1. -/
def aug (n : ℕ) : Poly := seed n 1 - 1

@[simp] theorem atOne_seed (n k : ℕ) : atOne (seed n k) = 1 := by simp [seed]
@[simp] theorem atOne_aug (n : ℕ) : atOne (aug n) = 0 := by
  rw [aug, map_sub, atOne_seed, map_one, sub_self]

lemma seed_pow (n k : ℕ) : seed n k = (seed n 1)^k := by
  rw [seed, seed, ← prod_pow]
  refine prod_congr rfl fun i _ => ?_
  rw [one_mul, ← pow_mul, Nat.mul_comm]

lemma moment_seed {n i : ℕ} (hi : i < n) :
    moment i (seed n 1) = ((n-1-i : ℕ) : ℤ) := by
  let t : ℕ → Poly := fun j => X j ^ (1 * (n-1-j))
  have h₁ : atOne (∏ j ∈ (range n).erase i, t j) = 1 := by simp [t]
  have h₀ : moment i (∏ j ∈ (range n).erase i, t j) = 0 := by
    rw [moment, pderiv_eq_zero_of_notMem_vars, map_zero]
    intro h
    obtain ⟨j, hj, hv⟩ := mem_biUnion.mp (vars_prod _ h)
    have hx := vars_pow _ _ hv
    rw [vars_X, mem_singleton] at hx
    exact (mem_erase.mp hj).1 hx.symm
  change moment i (∏ j ∈ range n, t j) = _
  rw [← mul_prod_erase _ t (mem_range.mpr hi), moment_mul, h₁, h₀, mul_zero, add_zero, mul_one]
  dsimp only [t]
  rw [one_mul, moment_pow, atOne_X, one_pow, moment, pderiv_X_self, map_one, mul_one, mul_one]

theorem moment_perm_aug {n : ℕ} {v : Perm} (hv : InRank n v) {i : ℕ} (hi : i < n) :
    moment i (rename v (aug n)) = ((n-1-v.symm i : ℕ) : ℤ) := by
  have h := moment_rename v v.injective (v.symm i) (aug n)
  rw [Equiv.apply_symm_apply] at h
  rw [h, aug, moment, map_sub, pderiv_one, sub_zero]
  exact moment_seed (hv.inv.lt hi)

def correction (i : ℕ) (g : Poly) : Poly := D i g - σ i g

theorem correction_pos {n i : ℕ} {b : Word} (hb : Valid n b) (hi : i+1 < n)
    (ha : Ascent i (perm b)) : 0 < atOne (correction i (rename (perm b) (aug n))) := by
  rw [correction, map_sub, atOne_rename, atOne_D, moment_perm_aug hb.inRank hi,
    moment_perm_aug hb.inRank (by omega : i < n)]
  have := hb.inRank.inv.lt hi
  unfold Ascent at ha
  omega

/-- Move a single vanishing factor through a suffix. Every deletion term is
nonnegative when the function f has nonnegative top evaluations on words of
length d. The suffix itself must be reduced. -/
theorem move_aug {n d : ℕ} {f : Poly} (hf : Van d f)
    (hpos : ∀ c, Valid n c → c.length = d → 0 ≤ J c f)
    (a b : Word) (ha : Valid n a) (hb : Valid n b) (rb : Reduced b)
    (hl : a.length + b.length = d+1) :
    J a (rename (perm b) (aug n) * act b f) ≤ J (a++b) (aug n * f) := by
  induction b generalizing a with
  | nil =>
    simp only [perm, act, List.append_nil]
    have he : (Equiv.refl ℕ : ℕ → ℕ) = id := rfl
    rw [he, rename_id_apply]
  | cons i b ih =>
    rw [Reduced] at rb
    have hc : Valid n (a ++ b) := by
      intro j hj
      exact (List.mem_append.mp hj).elim (ha j) (hb.tail j)
    have hi : Valid n (a ++ [i]) := by
      intro j hj
      rcases List.mem_append.mp hj with hj | hj
      · exact ha j hj
      rw [List.mem_singleton.mp hj]
      exact hb.head
    rw [List.length_cons] at hl
    have len : (a++b).length = d := by rw [List.length_append]; omega
    have he := ih (a++[i]) hi hb.tail rb.1 (by simp; omega)
    rw [List.append_assoc, List.singleton_append] at he
    refine le_trans ?_ he
    rw [J_append, act, act, act, D_leibniz, J_add]
    have hσ : rename (perm (i::b)) (aug n) = σ i (rename (perm b) (aug n)) := by
      rw [rename_rename]
      rfl
    rw [hσ]
    refine le_add_of_nonneg_right ?_
    change 0 ≤ J a (correction i _ * act b f)
    rw [(hf.act b).extract (by omega : a.length ≤ d-b.length), ← J_append]
    exact mul_nonneg (correction_pos hb.tail hb.head rb.2).le (hpos _ hc len)

/-- Strict positivity of the length-th forward difference for reduced words,
and nonnegativity for all words. The deletion of the initial letter suffices
for strictness. -/
theorem top_difference (n d : ℕ) :
    ∀ a, Valid n a → a.length = d →
      0 ≤ J a ((aug n)^d) ∧ (Reduced a → 0 < J a ((aug n)^d)) := by
  induction d with
  | zero =>
    intro a _ hl
    rw [List.eq_nil_of_length_eq_zero hl]
    simp [J, act]
  | succ d ih =>
    intro a ha hl
    by_cases hr : Reduced a
    · suffices 0 < J a (aug n ^ (d+1)) from ⟨this.le, fun _ => this⟩
      cases a with
      | nil => simp at hl
      | cons i b =>
        rw [Reduced] at hr
        rw [List.length_cons, Nat.add_right_cancel_iff] at hl
        have hm := move_aug (n := n) (d := d) (Van.pow (atOne_aug n) d)
          (fun c hc he => (ih c hc he).1) [i] b
          (valid_cons ha.head (valid_nil _)) ha.tail hr.1 (by simp; omega)
        rw [pow_succ']
        refine lt_of_lt_of_le ?_ hm
        rw [J, act, act, D_leibniz, map_add, map_mul, atOne_rename, atOne_rename,
          atOne_aug, zero_mul, zero_add, map_mul]
        exact mul_pos (correction_pos ha.tail ha.head hr.2) ((ih b ha.tail hl).2 hr.1)
    obtain ⟨b, hb, he⟩ := act_shorter hr
    have hz : J a ((aug n)^(d+1)) = 0 := by
      rw [J, he]
      exact (Van.pow (atOne_aug n) _).J_zero (by omega : b.length < d+1)
    exact ⟨hz.ge, fun hr' => (hr hr').elim⟩

end
end KeyLab
