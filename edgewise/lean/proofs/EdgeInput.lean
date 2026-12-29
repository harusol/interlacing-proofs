import EdgeReflect

/-! Polynomial formulation of the input, with no assumed interlacing between
consecutive simplex polynomials. Indices count the vertices of the original face. -/
noncomputable section
namespace Edge
open Polynomial RealRooted Finset

/-- h is the simplex polynomial and b is the boundary polynomial in its own dimension.
A is the table of monomial images. These are coefficient identities of uniform
triangulations, independent of the strong interlacing property. -/
structure FaceData (n : ℕ) (h b : ℕ → ℝ[X]) (A : ℕ → ℕ → ℝ[X]) : Prop where
  point : h 1 = 1
  constant : ∀ m, 1 ≤ m → m ≤ n → (h m).coeff 0 = 1
  sphere : ∀ m, 2 ≤ m → m ≤ n → (b m).natDegree = m-1 ∧ (b m).coeff (m-1) = 1
  symmetric : ∀ m, 2 ≤ m → m ≤ n → reflect m (h m - b m) = h m - b m
  first : ∀ m, 1 ≤ m → m ≤ n → A m 0 = h m
  last : ∀ m, 1 ≤ m → m ≤ n → A m m = reflect m (h m)
  recurrence : ∀ m, 1 ≤ m → m+1 ≤ n → ∀ i ≤ m+1,
    A (m+1) i = step m (A m) (h (m+1) - b (m+1)) i

/-- Conditions (i) and (ii) of Athanasiadis and Wagner, §6. StrictInterl
uses weak root comparisons and includes splitting of both nonzero polynomials. -/
def Strong (n : ℕ) (h b : ℕ → ℝ[X]) : Prop :=
  (∀ m, 2 ≤ m → m < n → (h m).Splits) ∧
  (∀ m, 2 ≤ m → m ≤ n → h m - b m = 0 ∨
    ((h m - b m).natDegree = m-1 ∧ HasNonnegCoeffs (h m - b m) ∧
      StrictInterl (h (m-1)) (h m - b m)))

variable {n : ℕ} {h b : ℕ → ℝ[X]} {A : ℕ → ℕ → ℝ[X]}

theorem Strong.theta (s : Strong n h b) {m : ℕ} (lo : 2 ≤ m) (hi : m ≤ n) :
    Above (h (m-1)) (h m - b m) ∧ (h m - b m).natDegree ≤ m-1 := by
  rcases s.2 m lo hi with hz|⟨hd,hp,ht⟩
  · rw [hz,natDegree_zero]
    exact ⟨⟨hasNonnegCoeffs_zero,Or.inl rfl⟩,Nat.zero_le _⟩
  · exact ⟨⟨hp,Or.inr ht⟩,hd.le⟩

theorem FaceData.degree (a : FaceData n h b A) (s : Strong n h b)
    {m : ℕ} (lo : 1 ≤ m) (hi : m ≤ n) : (h m).natDegree = m-1 := by
  rcases lo.eq_or_lt with e|lt
  · rw [← e,a.point,natDegree_one]
  obtain ⟨hb,top⟩ := a.sphere m lt hi
  obtain ⟨ht,dt⟩ := s.theta lt hi
  have pos := ht.1 (m-1)
  rw [coeff_sub,top] at pos
  have e : h m - b m + b m = h m := sub_add_cancel _ _
  refine le_antisymm ?_ (le_natDegree_of_ne_zero (by
    have := le_of_sub_nonneg pos
    exact (zero_lt_one.trans_le this).ne'))
  rw [← e]
  exact natDegree_add_le_of_degree_le dt hb.le

theorem FaceData.initial (a : FaceData n h b A) (hi : 1 ≤ n) : Ordered 1 (A 1) := by
  have h0 : A 1 0 = 1 := (a.first 1 le_rfl hi).trans a.point
  have h1 : A 1 1 = X := by rw [a.last 1 le_rfl hi,a.point,reflect_one, pow_one]
  have f : StrictInterl (1 : ℝ[X]) 1 := StrictInterl.refl one_ne_zero (by simp)
  have g : StrictInterl (1 : ℝ[X]) X := by
    simpa using strictInterl_mul_X_of_strictInterl_of_nonneg f
      hasNonnegCoeffs_one hasNonnegCoeffs_one
  constructor
  · intro i hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · rw [h0]; exact hasNonnegCoeffs_one
    · rw [h1]; exact hasNonnegCoeffs_X
  · intro i j hij hj
    rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
    · rw [show i = 0 by omega,h0]; exact f
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · rw [h0,h1]; exact g
    · rw [h1]; exact StrictInterl.refl g.2.1.1 g.2.1.2

theorem FaceData.append_theta (a : FaceData n h b A) (s : Strong n h b)
    {m : ℕ} (lo : 1 ≤ m) (hi : m+1 ≤ n) (row : Ordered m (A m)) :
    ∀ i ≤ m, Above (A m i) (h (m+1) - b (m+1)) := by
  have prev := a.first m lo (by omega)
  obtain ⟨ht,hd⟩ := s.theta (m := m+1) (by omega) hi
  refine extend row ?_ ?_ (hd.trans (by omega)) (a.symmetric _ (by omega) hi) ?_
  · rw [prev,a.degree s lo (by omega)]; omega
  · rw [prev,a.last m lo (by omega)]
  · rw [prev]; exact ht

theorem FaceData.ordered (a : FaceData n h b A) (s : Strong n h b)
    {m : ℕ} (lo : 1 ≤ m) (hi : m ≤ n) : Ordered m (A m) := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases z : m = 0
    · subst m; exact a.initial hi
    have hrow := ih (by omega) (by omega)
    have next := hrow.update (a.append_theta s (by omega) hi hrow)
    have eqn := a.recurrence m (by omega) hi
    constructor
    · intro i hle
      rw [eqn i hle]
      exact next.nn i hle
    · intro i j hij hj
      rw [eqn i (hij.trans hj),eqn j hj]
      exact next.pair i j hij hj

theorem FaceData.nn (a : FaceData n h b A) (s : Strong n h b)
    {m : ℕ} (lo : 1 ≤ m) (hi : m ≤ n) : HasNonnegCoeffs (h m) := by
  rw [← a.first m lo hi]
  exact (a.ordered s lo hi).nn 0 (Nat.zero_le _)

/-- The top-level interlacing used in the subdivision argument is derived here. -/
theorem FaceData.consecutive (a : FaceData n h b A) (s : Strong n h b)
    {m : ℕ} (lo : 1 ≤ m) (hi : m+1 ≤ n) : StrictInterl (h m) (h (m+1)) := by
  have row := a.ordered s lo (by omega : m ≤ n)
  have ht := a.append_theta s lo hi row 0 (Nat.zero_le _)
  have hw : Above (A m 0) (h (m+1)) := by
    rw [← a.first _ (by omega) hi,a.recurrence _ lo hi 0 (Nat.zero_le _),step,
      range_zero,sum_empty,mul_zero,add_zero]
    refine ht.add (Above.sum (fun i hil => ?_))
    have him : i ≤ m := Nat.le_of_lt_succ (mem_Ico.mp hil).2
    exact ⟨row.nn _ him,Or.inr (row.pair 0 i (Nat.zero_le _) him)⟩
  rw [a.first _ lo (by omega)] at hw
  exact hw.2.resolve_left (by
    intro e
    have hc := a.constant _ (by omega) hi
    rw [e,coeff_zero] at hc
    exact zero_ne_one hc)

#print axioms FaceData.consecutive
end Edge
