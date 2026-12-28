import KeyLab.Braid

/-!
Independence of reduced expressions, proved by moving a specified left
descent to the front using the two braid relations. No presentation theorem
for Coxeter groups is assumed.
-/

namespace KeyLab
noncomputable section

lemma perm_cons (i : ℕ) (a : Word) : perm (i::a) = left i (perm a) := rfl

lemma left_distant {i j : ℕ} (h : i+1 < j ∨ j+1 < i) (w : Perm) :
    left i (left j w) = left j (left i w) := by
  ext x
  exact s_distant h (w x)

lemma left_braid {i j : ℕ} (h : i+1 = j ∨ j+1 = i) (w : Perm) :
    left i (left j (left i w)) = left j (left i (left j w)) := by
  ext x
  rcases h with rfl | rfl
  · exact s_braid_next _ (w x)
  exact (s_braid_next _ (w x)).symm

lemma descent_transfer {i j : ℕ} {w : Perm} (hne : i ≠ j) (ha : Ascent j w)
    (hd : Descent i (left j w)) : Descent i w := by
  simp only [Ascent, Descent, left_inv] at *
  rcases (show i+1 = j ∨ j+1 = i ∨ (i+1 < j ∨ j+1 < i) by omega) with hij | hij | hij
  · subst j
    rw [s_left, s_out (by omega) (by omega)] at hd
    exact ha.trans hd
  · subst i
    rw [s_right, s_out (by omega) (by omega)] at hd
    exact hd.trans ha
  rw [s_out (j := i+1) (by omega) (by omega), s_out (by omega) (by omega)] at hd
  exact hd

lemma descent_adjacent {i j : ℕ} {w : Perm} (h : i+1 = j ∨ j+1 = i)
    (hd : Descent i (left j w)) : Descent j (left i w) := by
  simp only [Descent, left_inv] at *
  rcases h with rfl | rfl
  · rw [s_left, s_out (by omega) (by omega)] at hd
    rw [s_right, s_out (by omega) (by omega)]
    exact hd
  rw [s_right, s_out (by omega) (by omega)] at hd
  rw [s_left, s_out (by omega) (by omega)]
  exact hd

theorem align {i : ℕ} {a : Word} (ha : Reduced a) (hd : Descent i (perm a)) :
    ∃ b, perm a = perm (i::b) ∧ a.length = (i::b).length ∧ act a = act (i::b) := by
  induction hlen : a.length using Nat.strong_induction_on generalizing a i with
  | h n ih =>
    cases a with
    | nil => simp [Descent, perm] at hd
    | cons j a =>
      rw [← hlen]
      by_cases hij : i = j
      · subst j
        exact ⟨a, rfl, rfl, rfl⟩
      rw [Reduced] at ha
      rw [perm_cons] at hd
      obtain ⟨b, hp, hl, he⟩ := ih a.length (by rw [← hlen]; simp)
        ha.1 (descent_transfer hij ha.2 hd) rfl
      rcases (show (j+1 < i ∨ i+1 < j) ∨ (j+1 = i ∨ i+1 = j) by omega) with h | h
      · refine ⟨j::b, ?_, by simp [hl], ?_⟩
        · rw [perm_cons, hp, perm_cons, perm_cons, perm_cons, left_distant h]
        funext f
        rw [act, he, act, act, act, D_distant h]
      have hb := (reduced_congr hp hl).mp ha.1
      rw [Reduced] at hb
      have hpi : perm b = left i (perm a) := by rw [hp, perm_cons, left_left]
      have hdj : Descent j (perm b) := hpi.symm ▸ descent_adjacent (Or.symm h) hd
      obtain ⟨c, hp', hl', he'⟩ := ih b.length (by
        simp only [List.length_cons] at hl hlen
        omega) hb.1 hdj rfl
      refine ⟨j::i::c, ?_, by simp [hl, hl'], ?_⟩
      · simp only [perm_cons, hp, hp', left_braid h]
      funext f
      simp only [act, he, he', D_braid h]

/-- Every reduced expression for a given permutation acts identically. -/
theorem act_unique {a b : Word} (ha : Reduced a) (hb : Reduced b)
    (he : perm a = perm b) : act a = act b := by
  induction a generalizing b with
  | nil =>
    have h := hb.le_length he.symm
    have he' := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero h)
    rw [he']
  | cons i a ih =>
    rw [Reduced] at ha
    have hd : Descent i (perm b) := he ▸ ha.2.desc
    obtain ⟨c, hp, hl, he'⟩ := align hb hd
    have hc := (reduced_congr hp hl).mp hb
    rw [Reduced] at hc
    have he₀ : perm a = perm c := by
      have t := congrArg (left i) (he.trans hp)
      simpa only [perm_cons, left_left] using t
    rw [he']
    funext f
    rw [act, act, ih ha.1 hc.1 he₀]

theorem act_shorter {a : Word} (ha : ¬ Reduced a) :
    ∃ b, b.length < a.length ∧ act a = act b := by
  induction a with
  | nil => exact (ha trivial).elim
  | cons i a ih =>
    by_cases hr : Reduced a
    · have hd := (ascent_or_descent i (perm a)).resolve_left (fun h => ha ⟨hr, h⟩)
      obtain ⟨b, _, _, hb⟩ := align hr hd
      refine ⟨a, by simp, ?_⟩
      funext f
      rw [act, hb, act, D_idem]
    obtain ⟨b, hl, hb⟩ := ih hr
    refine ⟨i::b, by simpa using hl, ?_⟩
    funext f
    rw [act, act, hb]

theorem perm_reverse (a : Word) : perm a.reverse = (perm a).symm := by
  induction a with
  | nil => rfl
  | cons i a ih =>
    ext x
    rw [List.reverse_cons, perm_append, ih, perm_cons, perm_cons, left_inv]
    rfl

theorem reduced_reverse {a : Word} (ha : Reduced a) : Reduced a.reverse := by
  rw [reduced_iff_minimum]
  intro b hb
  rw [List.length_reverse]
  have h := ha.le_length (b := b.reverse) (by rw [perm_reverse, ← hb, perm_reverse]; rfl)
  simpa using h

theorem valid_reverse {n : ℕ} {a : Word} (ha : Valid n a) : Valid n a.reverse := by
  simpa [Valid] using ha

theorem Reduced.valid {n : ℕ} {a : Word} (ha : Reduced a) (hr : InRank n (perm a)) :
    Valid n a := by
  induction a with
  | nil => exact valid_nil n
  | cons i a ih =>
    rw [Reduced] at ha
    rw [perm_cons] at hr
    have hi := ha.2.desc.bound hr
    have hr' := hr.leftStep hi
    rw [left_left] at hr'
    exact valid_cons hi (ih ha.1 hr')

/-- Choose one reduced expression. All statements involving it can use
act_unique to switch to any other expression. -/
def expression {n : ℕ} {w : Perm} (hw : InRank n w) : Word := hw.representation.choose

theorem expression_valid {n : ℕ} {w : Perm} (hw : InRank n w) :
    Valid n (expression hw) := hw.representation.choose_spec.1

theorem expression_reduced {n : ℕ} {w : Perm} (hw : InRank n w) :
    Reduced (expression hw) := hw.representation.choose_spec.2.1

theorem expression_perm {n : ℕ} {w : Perm} (hw : InRank n w) :
    perm (expression hw) = w := hw.representation.choose_spec.2.2

theorem expression_length {n : ℕ} {w : Perm} (hw : InRank n w) :
    (expression hw).length = invCount n w := by
  rw [← (reduced_iff (expression_valid hw)).mp (expression_reduced hw), expression_perm]

end
end KeyLab
