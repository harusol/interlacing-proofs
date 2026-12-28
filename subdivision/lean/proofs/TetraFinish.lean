import FiveLocal
import StripGlobal
import TetraFactor

namespace General

/-- Each integer minor has the same sign as its image over the rationals. -/
private theorem tn_of_cast {M : Matrix ℤ ℤ ℤ}
    (h : Spline.TN (M.map (Int.castRingHom ℚ))) : Spline.TN M := by
  intro n r c hr hc
  have hm : (0 : ℚ) ≤ ((M.submatrix r c).det : ℚ) := by
    change 0 ≤ (Int.castRingHom ℚ) (M.submatrix r c).det
    rw [RingHom.map_det]
    exact h n r c hr hc
  exact_mod_cast hm

theorem sufficient (s B d c : ℤ) (h : allowed s B d c) :
    Spline.TN (lace (table s B d c)) := by
  obtain ⟨x, hx⟩ := Five.of_allowed h
  apply tn_of_cast
  rw [Tetra.factor hx]
  exact Strip.global_tn _ (Five.local_tn hx) _ hx.hd

private theorem eight_of_tn {s B d c : ℤ} (h : Spline.TN (lace (table s B d c))) :
    eight s B d c :=
  extract_eight s B d c (fun n _ => h n)

theorem characterization (s B d c : ℤ) (hs : 0 ≤ s) (hb : 0 ≤ B) (hd : 0 ≤ d)
    (hf : 0 < total s B d c) : Spline.TN (lace (table s B d c)) ↔ allowed s B d c := by
  refine ⟨fun h => ?_, sufficient s B d c⟩
  exact eight_imply_allowed s B d c hs hb hd hf (eight_of_tn h)

theorem finite_test (s B d c : ℤ) (hs : 0 ≤ s) (hb : 0 ≤ B) (hd : 0 ≤ d)
    (hf : 0 < total s B d c) : Spline.TN (lace (table s B d c)) ↔ eight s B d c := by
  refine ⟨eight_of_tn, fun h => ?_⟩
  exact sufficient s B d c (eight_imply_allowed s B d c hs hb hd hf h)

#print axioms sufficient
#print axioms characterization
#print axioms finite_test

end General
