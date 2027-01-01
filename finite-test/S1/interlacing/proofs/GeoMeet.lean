import GeoLift
import Mathlib.Analysis.Convex.Hull
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace Geo

noncomputable section
abbrev Space := Fin 4 → ℝ

def pos (i : Nat) : Space := fun j => coord (pt i) j.val

def hull (s : List Nat) := convexHull ℝ (pos '' {i | i ∈ s})

def evalPlane (t : Tet) (x : Space) : ℝ :=
  (plane t).1 * x 0 + (plane t).2.1 * x 1 + (plane t).2.2.1 * x 2 + (plane t).2.2.2 * x 3

def sep (t u : Tet) (x : Space) : ℝ :=
  (volume u : ℝ) * evalPlane t x - (volume t : ℝ) * evalPlane u x

theorem eval_pos (t : Tet) (i : Nat) :
    evalPlane t (pos i) = (dot (plane t) (pt i) : ℝ) := by
  unfold evalPlane pos
  cases pt i with
  | mk a p =>
    rcases p with ⟨b,c,d⟩
    cases plane t with
    | mk e q =>
      rcases q with ⟨f,g,h⟩
      change (e : ℝ)*a + (f : ℝ)*b + (g : ℝ)*c + (h : ℝ)*d =
        ((e*(a:Int)+f*b+g*c+h*d : Int) : ℝ)
      push_cast
      rfl

theorem sep_pos (t u : Tet) (i : Nat) : sep t u (pos i) =
    (volume t : ℝ) * (gap u i : ℝ) - (volume u : ℝ) * (gap t i : ℝ) := by
  rw [sep, eval_pos, eval_pos, gap, gap]
  push_cast
  ring

theorem sep_add (t u : Tet) (x y : Space) (a b : ℝ) :
    sep t u (a • x + b • y) = a * sep t u x + b * sep t u y := by
  simp only [sep, evalPlane, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem hull_side {s : List Nat} {K : Set Space} (hK : Convex ℝ K)
    (L : Space → ℝ) (lin : ∀ x y a b, L (a • x + b • y) = a * L x + b * L y)
    (check : ∀ i ∈ s, 0 ≤ L (pos i) ∧ (L (pos i) = 0 → pos i ∈ K)) :
    hull s ⊆ {x | 0 ≤ L x ∧ (L x = 0 → x ∈ K)} := by
  apply convexHull_min
  · rintro _ ⟨i, hi, rfl⟩
    exact check i hi
  intro x hx y hy a b ha hb hab
  change 0 ≤ L _ ∧ (L _ = 0 → _)
  rw [lin]
  have h1 := mul_nonneg ha hx.1
  have h2 := mul_nonneg hb hy.1
  refine ⟨add_nonneg h1 h2, fun h => ?_⟩
  rcases eq_or_lt_of_le ha with h0|h0
  · have hb1 : b = 1 := by linarith
    subst b
    rw [← h0, zero_smul, zero_add, one_smul]
    exact hy.2 (by linarith)
  rcases eq_or_lt_of_le hb with h3|h3
  · have ha1 : a = 1 := by linarith
    subst a
    rw [← h3, zero_smul, add_zero, one_smul]
    exact hx.2 (by linarith)
  have ex : a * L x = 0 := by linarith
  have ey : b * L y = 0 := by linarith
  exact hK (hx.2 ((mul_eq_zero.mp ex).resolve_left h0.ne'))
    (hy.2 ((mul_eq_zero.mp ey).resolve_left h3.ne')) ha hb hab

theorem valid {t : Tet} (ht : t ∈ cells) {i : Nat} (hi : i ∈ verts t) : i < 30 := by
  simpa using List.all_eq_true.mp (List.all_eq_true.mp generated.2.2 t ht) i hi

theorem side {t u : Tet} (ht : t ∈ cells) (hu : u ∈ cells) :
    hull (verts t) ⊆ {x | 0 ≤ sep t u x ∧
      (sep t u x = 0 → x ∈ hull ((verts t).filter (verts u).contains))} := by
  apply hull_side (convex_convexHull ℝ _) _ (sep_add t u)
  intro i hi
  have hr := List.mem_range.mpr (valid ht hi)
  have z := lower t ht i hr
  rw [if_pos hi] at z
  rw [sep_pos, z, Int.cast_zero, mul_zero, sub_zero]
  have g := lower u hu i hr
  split at g
  · rw [g, Int.cast_zero, mul_zero]
    refine ⟨le_rfl, fun _ => subset_convexHull ℝ _ ?_⟩
    exact ⟨i, List.mem_filter.mpr ⟨hi, by simp [*]⟩, rfl⟩
  · have vp : (0 : ℝ) < volume t := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (volumes.2 t ht))
    have gp : (0 : ℝ) < gap u i := Int.cast_pos.mpr g
    exact ⟨(mul_pos vp gp).le, fun e => False.elim ((mul_pos vp gp).ne' e)⟩

theorem meet {t u : Tet} (ht : t ∈ cells) (hu : u ∈ cells) :
    hull (verts t) ∩ hull (verts u) = hull ((verts t).filter (verts u).contains) := by
  apply Set.Subset.antisymm
  · rintro x ⟨xt,xu⟩
    obtain ⟨h, he⟩ := side ht hu xt
    have g := (side hu ht xu).1
    apply he
    unfold sep at h g ⊢
    linarith
  · apply Set.subset_inter
    · exact convexHull_mono (Set.image_mono fun _ hi => (List.mem_filter.mp hi).1)
    · exact convexHull_mono (Set.image_mono fun _ hi => List.contains_iff_mem.mp
        (List.mem_filter.mp hi).2)

#print axioms meet
end
end Geo
