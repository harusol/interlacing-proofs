import KnotsMinor
import SplineChain
import Mathlib.Algebra.Order.Field.Basic

noncomputable section
namespace Spline.Knots
open Matrix
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Order n+1; a,u,v,b are the first, second, penultimate and last old knots. -/
def left (a v b c : R) : R :=
  if c ≤ a then 0 else if b ≤ c then 1 else (c-a) / (max c v-a)

def right (a u b c : R) : R :=
  if c ≤ a then 1 else if b ≤ c then 0 else (b-c) / (b-min c u)

theorem inside {a b c : R} (v u : R) (ha : a < c) (hb : c < b) :
    0 < left a v b c ∧ left a v b c ≤ 1 ∧ 0 < right a u b c ∧ right a u b c ≤ 1 := by
  have hl := sub_pos.mpr (lt_of_lt_of_le ha (le_max_left c v))
  have hr := sub_pos.mpr (lt_of_le_of_lt (min_le_left c u) hb)
  simp only [left, right, if_neg ha.not_ge, if_neg hb.not_ge]
  exact ⟨div_pos (sub_pos.mpr ha) hl, (div_le_one hl).mpr (sub_le_sub_right (le_max_left _ _) _),
    div_pos (sub_pos.mpr hb) hr, (div_le_one hr).mpr (sub_le_sub_left (min_le_left _ _) _)⟩

theorem nonneg (a u v b c : R) : 0 ≤ left a v b c ∧ 0 ≤ right a u b c := by
  by_cases ha : c ≤ a
  · simp [left, right, ha]
  by_cases hb : b ≤ c
  · simp [left, right, ha, hb]
  have h := inside v u (lt_of_not_ge ha) (lt_of_not_ge hb)
  exact ⟨h.1.le, h.2.2.1.le⟩

variable (g : ℤ → R) (n : ℕ) (c : R)

def L (j : ℤ) := left (g j) (g (j+n)) (g (j+n+1)) c
def D (j : ℤ) := right (g j) (g (j+1)) (g (j+n+1)) c

def step : Matrix ℤ ℤ R := fun i j =>
  if i = j then L g n c j else if i = j+1 then D g n c j else 0

theorem isInsertion : Insertion (step g n c) := by
  constructor
  · intro i j
    have h := nonneg (g j) (g (j+1)) (g (j+n)) (g (j+n+1)) c
    unfold step
    split_ifs <;> first | exact h.1 | exact h.2 | exact le_rfl
  · intro i j h
    unfold step at h
    split_ifs at h <;> tauto

theorem separated : Separated (step g n c) := by
  intro i i' j j' hj h h'
  have := (isInsertion g n c).2 _ _ h
  have := (isInsertion g n c).2 _ _ h'
  omega

omit [IsStrictOrderedRing R] in
/-- If c coincides with the left endpoint the entire column shifts. -/
theorem before (i j : ℤ) (ha : c ≤ g j) :
    step g n c i j = if i = j+1 then 1 else 0 := by
  simp only [step, L, D, left, right, if_pos ha]
  split_ifs <;> first | rfl | omega

omit [IsStrictOrderedRing R] in
/-- If c coincides with the right endpoint the column stays put. -/
theorem after (i j : ℤ) (ha : g j < c) (hb : g (j+n+1) ≤ c) :
    step g n c i j = if i = j then 1 else 0 := by
  simp [step, L, D, left, right, ha.not_ge, hb]

def rect (s : ℤ) (q : ℕ) : Matrix (Fin (q+1)) (Fin q) R :=
  (step g n c).submatrix (fun i => s+i.val) (fun j => s+j.val)

theorem rect_minor (s : ℤ) (q k : ℕ) (r : Fin k → Fin (q+1)) (t : Fin k → Fin q)
    (hr : StrictMono r) (ht : StrictMono t) :
    ((rect g n c s q).submatrix r t).det = ∏ i, rect g n c s q (r i) (t i) := by
  have hm (d : ℕ) : StrictMono (fun i : Fin d => s+(i.val : ℤ)) := by
    intro i j h
    dsimp
    omega
  exact (separated g n c).minor ((hm _).comp hr) ((hm _).comp ht)

theorem rect_tn (s : ℤ) (q : ℕ) : TN (rect g n c s q) := by
  intro k r t hr ht
  rw [rect_minor _ _ _ _ _ _ _ _ hr ht]
  exact Finset.prod_nonneg fun _ _ => (isInsertion g n c).1 _ _

#print axioms rect_tn
#print axioms isInsertion
end Spline.Knots
