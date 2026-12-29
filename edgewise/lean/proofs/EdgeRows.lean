import EdgeSum
import RealRooted.WagnerRightSum
import RealRooted.WagnerX.NonnegativeRoots

/-! The triangle update of Athanasiadis, Lemma 6.3. -/
noncomputable section
namespace Edge
open Polynomial Finset RealRooted

/-- The row is indexed from 0 through n. -/
structure Ordered (n : ℕ) (A : ℕ → ℝ[X]) : Prop where
  nn : ∀ i ≤ n, HasNonnegCoeffs (A i)
  pair : ∀ i j, i ≤ j → j ≤ n → StrictInterl (A i) (A j)

def step (n : ℕ) (A : ℕ → ℝ[X]) (t : ℝ[X]) (i : ℕ) :=
  t + (∑ k ∈ Ico i (n+1), A k) + X * ∑ k ∈ range i, A k

variable {n : ℕ} {A : ℕ → ℝ[X]} {t U V : ℝ[X]}

/-- Each index moving from the suffix to the prefix acquires a factor of X. -/
theorem gap (hv : HasNonnegCoeffs V) (hn : V ≠ 0) (hs : V.Splits)
    (h : Above V U) : StrictInterl (U+V) (U+X*V) := by
  have vv := StrictInterl.refl hn hs
  have vx := strictInterl_mul_X_of_strictInterl_of_nonneg vv hv hv
  rcases h.2 with e|vu
  · simpa only [e,zero_add] using vx
  have u := h.1.pos_leadingCoeff vu.2.1.1
  have v := hv.pos_leadingCoeff hn
  have ux := strictInterl_mul_X_of_strictInterl_of_nonneg vu hv h.1
  have uu := StrictInterl.refl vu.2.1.1 vu.2.1.2
  exact (uu.add_of_right_of_posLeadingCoeff vu u v).add_of_left
    (ux.add_of_right_of_posLeadingCoeff vx u v) u
    ((hasNonnegCoeffs_X.mul hv).pos_leadingCoeff vx.2.1.1)

theorem sum_before {S : Finset ℕ} (hne : S.Nonempty)
    (hp : ∀ i ∈ S, HasNonnegCoeffs (A i) ∧ A i ≠ 0)
    (h : ∀ i ∈ S, Above (A i) U) :
    (∑ i ∈ S, A i) ≠ 0 ∧ Above (∑ i ∈ S, A i) U := by
  induction S using Finset.induction_on with
  | empty => simp at hne
  | @insert i S hi ih =>
    rw [sum_insert hi]
    obtain ⟨pi,ni⟩ := hp i (mem_insert_self ..)
    have ui := h i (mem_insert_self ..)
    rcases S.eq_empty_or_nonempty with e|hs
    · rw [e,sum_empty,add_zero]; exact ⟨ni,ui⟩
    have pp := fun j hj => hp j (mem_insert_of_mem hj)
    obtain ⟨ns,us⟩ := ih hs pp (fun j hj => h j (mem_insert_of_mem hj))
    have ps := hasNonnegCoeffs_finsetSum S A (fun j hj => (pp j hj).1)
    refine ⟨add_ne_zero_of_hasNonnegCoeffs_of_right_ne_zero pi ps ns,ui.1,?_⟩
    by_cases hu : U = 0
    · exact Or.inl hu
    exact Or.inr ((ui.2.resolve_left hu).add_of_right_of_posLeadingCoeff
      (us.2.resolve_left hu) (pi.pos_leadingCoeff ni) (ps.pos_leadingCoeff ns))

theorem Ordered.step_pair (a : Ordered n A) (ht : ∀ i ≤ n, Above (A i) t)
    {i j : ℕ} (hij : i < j) (hj : j ≤ n+1) :
    StrictInterl (step n A t i) (step n A t j) := by
  let U := t + (∑ k ∈ Ico j (n+1), A k) + X * ∑ k ∈ range i, A k
  let V := ∑ k ∈ Ico i j, A k
  have mem (k : ℕ) (hk : k ∈ Ico i j) : i ≤ k ∧ k ≤ n := by
    rw [mem_Ico] at hk; omega
  have side (k : ℕ) (hk : k ∈ Ico i j) : Above (A k) U := by
    have hkn := (mem k hk).2
    have hkj := (mem_Ico.mp hk).2
    apply Above.add ((ht k hkn).add (Above.sum _))
    · rw [mul_sum]
      apply Above.sum
      intro l hl
      have hlk := (mem_range.mp hl).le.trans (mem k hk).1
      have hln := hlk.trans hkn
      exact ⟨hasNonnegCoeffs_X.mul (a.nn l hln),
        Or.inr (strictInterl_mul_X_of_strictInterl_of_nonneg
          (a.pair l k hlk hkn) (a.nn l hln) (a.nn k hkn))⟩
    · intro l hl
      rw [mem_Ico] at hl
      exact ⟨a.nn l (by omega), Or.inr (a.pair k l (by omega) (by omega))⟩
  have pos (k : ℕ) (hk : k ∈ Ico i j) := a.nn k (mem k hk).2
  have live (k : ℕ) (hk : k ∈ Ico i j) := (a.pair k k le_rfl (mem k hk).2).1.1
  obtain ⟨hn,hvu⟩ := sum_before (A := A) (S := Ico i j) ⟨i, mem_Ico.mpr ⟨le_rfl, hij⟩⟩
    (fun k hk => ⟨pos k hk, live k hk⟩) side
  have v : Above (A i) V := Above.sum (fun k hk =>
    ⟨pos k hk, Or.inr (a.pair i k (mem k hk).1 (mem k hk).2)⟩)
  have e : step n A t i = U+V := by
    unfold step U V
    rw [← sum_Ico_consecutive A hij.le hj]
    ring
  have f : step n A t j = U+X*V := by
    unfold step U V
    rw [← sum_range_add_sum_Ico A hij.le]
    ring
  rw [e,f]
  exact gap v.1 hn (v.2.resolve_left hn).2.1.2 hvu

theorem Ordered.update (a : Ordered n A) (ht : ∀ i ≤ n, Above (A i) t) :
    Ordered (n+1) (step n A t) := by
  constructor
  · intro i hi
    exact ((ht 0 (by omega)).1.add (hasNonnegCoeffs_finsetSum _ _ fun k hk =>
      a.nn k (by have := mem_Ico.mp hk; omega))).add
      (hasNonnegCoeffs_X.mul (hasNonnegCoeffs_finsetSum _ _ fun k hk =>
        a.nn k (by have := mem_range.mp hk; omega)))
  · intro i j hij hj
    rcases hij.eq_or_lt with rfl|hlt
    · by_cases h : i = 0
      · subst i
        have f := (a.step_pair ht (i := 0) (j := 1) (by omega) (by omega)).1
        exact StrictInterl.refl f.1 f.2
      · have f := (a.step_pair ht (i := 0) (j := i) (by omega) hj).2.1
        exact StrictInterl.refl f.1 f.2
    exact a.step_pair ht hlt hj

end Edge
