import SplineBinet
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-! A finite, rational substitute for regularization by a strictly totally
positive matrix. A minor vanishing throughout a class stable under small
positive adjacent row additions vanishes there on every row selection. -/
noncomputable section
namespace LaceWindow
open Matrix Finset
variable {m n k : ℕ}

def Adj (a b : Fin m) : Prop := a.val + 1 = b.val ∨ b.val + 1 = a.val

def mix (A : Matrix (Fin m) (Fin n) ℚ) (a b : Fin m) (t : ℚ) :=
  A.updateRow a (A a + t • A b)

private theorem mix_det {r : Fin k → Fin m} (hr : StrictMono r) (c : Fin k → Fin n)
    (A : Matrix (Fin m) (Fin n) ℚ) (i : Fin k) (b : Fin m) (t : ℚ) :
    ((mix A (r i) b t).submatrix r c).det =
    (A.submatrix r c).det + t * (A.submatrix (Function.update r i b) c).det := by
  let B := A.submatrix r c
  let y := fun j => A b (c j)
  have h : (mix A (r i) b t).submatrix r c = B.updateRow i (B i + t • y) := by
    ext u v
    by_cases e : u = i
    · subst u; simp [mix, B, y]
    · simp [mix, updateRow_apply, B, e, hr.injective.ne e]
  have h' : A.submatrix (Function.update r i b) c = B.updateRow i y := by
    ext u v
    by_cases e : u = i <;> simp [updateRow_apply, B, y, e]
  rw [h, h', det_updateRow_add, det_updateRow_smul, updateRow_eq_self]

/-- Nonnegativity for one fixed column tuple, with rows unrestricted. -/
def OnCols (A : Matrix (Fin m) (Fin n) ℚ) (c : Fin k → Fin n) : Prop :=
  ∀ r : Fin k → Fin m, StrictMono r → 0 ≤ (A.submatrix r c).det

private theorem mix_miss {r : Fin k → Fin m} {a : Fin m} (h : ¬∃ i, r i = a)
    (c : Fin k → Fin n) (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m) (t : ℚ) :
    (mix A a b t).submatrix r c = A.submatrix r c := by
  ext i j
  simp [mix, updateRow_apply, show r i ≠ a from fun e => h ⟨i,e⟩]

theorem OnCols.mix {A : Matrix (Fin m) (Fin n) ℚ} {c : Fin k → Fin n} (h : OnCols A c)
    {a b : Fin m} (hab : Adj a b) {t : ℚ} (ht : 0 < t) :
    OnCols (LaceWindow.mix A a b t) c := by
  intro r hr
  by_cases hit : ∃ i, r i = a
  · obtain ⟨i,rfl⟩ := hit
    rw [mix_det hr]
    refine add_nonneg (h r hr) (mul_nonneg ht.le ?_)
    let f := Function.update r i b
    have hf : Monotone f := by
      apply monotone_iff_forall_lt.mpr
      intro u v huv
      have := hr huv
      unfold Adj at hab
      simp only [f, Function.update_apply]
      split_ifs <;> subst_vars <;> omega
    by_cases inj : Function.Injective f
    · exact h f (hf.strictMono_of_injective inj)
    unfold Function.Injective at inj
    push Not at inj
    obtain ⟨u,v,huv,hne⟩ := inj
    change 0 ≤ (A.submatrix f c).det
    rw [det_zero_of_row_eq hne (by funext j; simp [huv])]
  · rw [mix_miss hit]; exact h _ hr

theorem mix_negative {A : Matrix (Fin m) (Fin n) ℚ}
    {r : Fin k → Fin m} {c : Fin k → Fin n} (hr : StrictMono r)
    (hd : (A.submatrix r c).det < 0) (a b : Fin m) :
    ∃ t : ℚ, 0 < t ∧ ((mix A a b t).submatrix r c).det < 0 := by
  by_cases hit : ∃ i, r i = a
  · obtain ⟨i,rfl⟩ := hit
    let D := (A.submatrix r c).det
    let E := (A.submatrix (Function.update r i b) c).det
    by_cases he : E ≤ 0
    · refine ⟨1, one_pos, ?_⟩
      rw [mix_det hr, one_mul]
      exact add_neg_of_neg_of_nonpos hd he
    have hp : 0 < E+1 := add_pos (lt_of_not_ge he) one_pos
    let t := -D / (E+1)
    have ht : 0 < t := div_pos (neg_pos.mpr hd) hp
    refine ⟨t, ht, ?_⟩
    rw [mix_det hr]
    have eq : t * (E+1) = -D := div_mul_cancel₀ _ hp.ne'
    have lt : t * E < -D := (mul_lt_mul_of_pos_left (lt_add_one E) ht).trans_eq eq
    exact (add_lt_add_right lt D).trans_eq (add_neg_cancel _)
  · refine ⟨1, one_pos, ?_⟩
    rwa [mix_miss hit]

/-- Full column rank in the form required for testing individual minors. -/
def IndependentCols (A : Matrix (Fin m) (Fin n) ℚ) : Prop :=
  ∀ {k : ℕ} (c : Fin k → Fin n), StrictMono c → ∀ z : Fin k → ℚ,
    (∀ i, (fun j => A i (c j)) ⬝ᵥ z = 0) → z = 0

theorem IndependentCols.minor {A : Matrix (Fin m) (Fin n) ℚ}
    (hi : IndependentCols A) {c : Fin k → Fin n} (hc : StrictMono c) :
    ∃ r : Fin k → Fin m, StrictMono r ∧ (A.submatrix r c).det ≠ 0 := by
  let B := A.submatrix id c
  have hinj : Function.Injective (Bᵀ * B).mulVec := by
    intro u v he
    have hz : (Bᵀ * B) *ᵥ (u - v) = 0 := by rw [mulVec_sub, he, sub_self]
    have hd := congrArg (fun y => (u-v) ⬝ᵥ y) hz
    dsimp only at hd
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, dotProduct_zero,
      dotProduct_self_eq_zero] at hd
    exact sub_eq_zero.mp (hi c hc _ (fun i => congrFun hd i))
  have hd := ((isUnit_iff_isUnit_det _).mp (mulVec_injective_iff_isUnit.mp hinj)).ne_zero
  rw [Spline.cauchyBinet] at hd
  obtain ⟨s,_,hs⟩ := exists_ne_zero_of_sum_ne_zero hd
  split_ifs at hs with he
  · exact ⟨_, (s.orderEmbOfFin he).strictMono, right_ne_zero_of_mul hs⟩
  · exact (hs rfl).elim


/-- There is always a path of elementary moves from an ordered selection to
the initial segment. Argue by minimizing the sum within any closed class. -/
private theorem initial_tuple (P : (Fin k → Fin m) → Prop)
    (move : ∀ r s, StrictMono r → StrictMono s → P r → ∀ i, Adj (r i) (s i) →
      (∀ j, j ≠ i → s j = r j) → P s)
    (r₀ : Fin k → Fin m) (h₀ : StrictMono r₀) (hr₀ : P r₀) :
    ∃ r, StrictMono r ∧ P r ∧ ∀ i, (r i).val = i.val := by
  classical
  let R := univ.filter (fun r => StrictMono r ∧ P r)
  have hm : r₀ ∈ R := mem_filter.mpr ⟨mem_univ _,h₀,hr₀⟩
  obtain ⟨r,hr,hmin⟩ := exists_min_image R (fun f => ∑ i, (f i).val) ⟨_,hm⟩
  obtain ⟨hs,hp⟩ := (mem_filter.mp hr).2
  refine ⟨r, hs, hp, ?_⟩
  by_contra! h
  let D := univ.filter (fun i => (r i).val ≠ i.val)
  obtain ⟨j,hj⟩ := h
  obtain ⟨i,hi,hi'⟩ := exists_min_image D id ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  have prev (j : Fin k) (hj : j < i) : (r j).val = j.val := by
    by_contra e
    exact hj.not_ge (hi' j (mem_filter.mpr ⟨mem_univ _,e⟩))
  have gt : i.val < (r i).val := by
    have ne := (mem_filter.mp hi).2
    by_cases hz : i.val = 0
    · omega
    let p : Fin k := ⟨i.val-1, by omega⟩
    have val : p.val = i.val-1 := rfl
    have lt : p < i := by omega
    have := prev p lt
    have := hs lt
    omega
  let b : Fin m := ⟨(r i).val - 1, by omega⟩
  have eb : b.val+1 = (r i).val := by simp only [b]; omega
  let s := Function.update r i b
  have si : s i = b := by simp [s]
  have sj (j) (hj : j ≠ i) : s j = r j := by simp [s,hj]
  have ht : StrictMono s := by
    intro u v huv
    by_cases eu : u = i
    · subst u
      rw [si,sj v huv.ne']
      have := hs huv
      omega
    rw [sj _ eu]
    by_cases ev : v = i
    · subst v
      rw [si]
      have := prev u huv
      omega
    rw [sj _ ev]
    exact hs huv
  have hq := move r s hs ht hp i (Or.inr (by rw [si,eb])) sj
  apply (hmin s (mem_filter.mpr ⟨mem_univ _,ht,hq⟩)).not_gt
  apply sum_lt_sum
  · intro u _
    by_cases eu : u = i
    · subst u; rw [si]; omega
    rw [sj _ eu]
  · exact ⟨i,mem_univ _,by rw [si]; omega⟩

/-- Propagate an identity between minors without taking limits or adjoining
irrational entries. The hypothesis concerns the whole class, not one matrix. -/
theorem mix_propagate (Q : Matrix (Fin m) (Fin n) ℚ → Prop)
    (stable : ∀ A, Q A → ∀ a b, Adj a b → ∃ t : ℚ, 0 < t ∧ Q (mix A a b t))
    (c : Fin k → Fin n) (r₀ : Fin k → Fin m) (h₀ : StrictMono r₀)
    (zero : ∀ A, Q A → (A.submatrix r₀ c).det = 0)
    (s₀ : Fin k → Fin m) (hs₀ : StrictMono s₀) :
    ∀ A, Q A → (A.submatrix s₀ c).det = 0 := by
  let P := fun r => ∀ A, Q A → (A.submatrix r c).det = 0
  have step (r s : Fin k → Fin m) (hr : StrictMono r) (_ : StrictMono s)
      (hp : P r) (i) (hab : Adj (r i) (s i)) (he : ∀ j, j ≠ i → s j = r j) : P s := by
    intro A hA
    obtain ⟨t,ht,hq⟩ := stable A hA _ _ hab
    have hh := hp _ hq
    have e : Function.update r i (s i) = s := by
      funext j
      by_cases hji : j = i
      · subst j; simp
      simp [hji,he j hji]
    rw [mix_det hr, hp _ hA, e, zero_add] at hh
    exact (mul_eq_zero.mp hh).resolve_left ht.ne'
  have step' (r s : Fin k → Fin m) (hr : StrictMono r) (hs : StrictMono s)
      (hp : ¬P r) (i) (hab : Adj (r i) (s i)) (he : ∀ j, j ≠ i → s j = r j) : ¬P s :=
    fun h => hp (step s r hs hr h i hab.symm (fun j hj => (he j hj).symm))
  change P s₀
  by_contra hn
  obtain ⟨r,_,hr,er⟩ := initial_tuple P step r₀ h₀ zero
  obtain ⟨s,_,hs,es⟩ := initial_tuple (fun r => ¬P r) step' s₀ hs₀ hn
  have eq : r = s := funext fun i => Fin.ext ((er i).trans (es i).symm)
  exact hs (eq ▸ hr)

#print axioms mix_propagate
#print axioms IndependentCols.minor
end LaceWindow
