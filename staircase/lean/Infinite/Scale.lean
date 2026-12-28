import Infinite.Dual
import Infinite.Separation
import Rank29.Continuation

/-!
The common Vandermonde denominator is positive. Retaining it throughout
gives the six unnormalised integers directly, without division.
-/
namespace KeyLab.Unbounded
noncomputable section
open Kernel Sparse Polynomial Finset

def scaled {n : ℕ} {z : Perm} (hz : InRank n z) :=
  C (normalizer n : ℝ) * specPoly hz

lemma normalizer_ne (n : ℕ) : (normalizer n : ℝ) ≠ 0 := by
  exact_mod_cast (normalizer_pos n).ne'

theorem scaled_sample {n p r : ℕ} {z : Perm} {t : Tape} (hz : InRank n z)
    (hp : 15 ≤ p) (he : dual p hz = lin (atom n p) t)
    (hr : invCount n z + r = numPairs n) (m : ℕ) :
    (-1 : ℝ)^r * A (scaled hz) (invCount n z) m = exactSample t n m := by
  have h := weight_eval n m t
  rw [Sparse.continuation hz hp he,eval_mul,eval_C,eval_comp,eval_sub,eval_neg,eval_X,eval_one] at h
  rw [A,scaled,eval_mul,eval_C,← mul_assoc,← pow_add,Nat.add_comm,hr,← mul_assoc]
  exact h

theorem w_sample {n : ℕ} (hn : 29 ≤ n) (m : ℕ) :
    A (scaled (w_rank hn)) (invCount n (w n)) m = V n m := by
  have h := scaled_sample (w_rank hn) (by omega : 15 ≤ n+7) (w_expansion hn) (w_length hn) m
  rw [show (-1 : ℝ)^8 = 1 by norm_num,one_mul] at h
  exact h

theorem g_sample {n : ℕ} (hn : 29 ≤ n) (m : ℕ) :
    A (scaled (g_rank hn)) (invCount n (g n)) m = U n m := by
  have he : invCount n (g n) + 7 = numPairs n := by rw [g_length hn]; exact w_length hn
  have h := scaled_sample (g_rank hn) (by omega : 15 ≤ n+7) (g_expansion hn) he m
  rw [show (-1 : ℝ)^7 = -1 by norm_num,neg_one_mul] at h
  rw [U,Int.cast_neg,← h,neg_neg]

lemma numerator_scale {d : ℕ} {Y : ℝ[X]} (hy : Y.natDegree ≤ d) (a : ℝ) :
    numerator (C a * Y) d = C a * numerator Y d := by
  ext i
  rw [coeff_C_mul]
  by_cases hi : i ≤ d
  · have hm : d-i ≤ d := Nat.sub_le _ _
    rw [← Nat.sub_sub_self hi,numerator_high ((natDegree_C_mul_le a Y).trans hy) hm,
      numerator_high hy hm,mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [A,A,eval_mul,eval_C]
    ring
  simp [numerator,PowerSeries.coeff_trunc, show ¬ i < d+1 by omega]

theorem scaled_top {n : ℕ} {z : Perm} (hz : InRank n z) {v : Triple}
    (hd : 3 ≤ invCount n z) (hv : Values (scaled hz) (invCount n z) v) :
    Top (invCount n z) (C (normalizer n : ℝ) * keyH hz) v := by
  have hy := (specPoly_degree hz).le
  have ht := top_of_values hd ((natDegree_C_mul_le _ _).trans hy) hv
  rw [numerator_scale hy] at ht
  rw [keyH,H,specPoly_degree]
  exact ht

lemma scaled_zero {n : ℕ} {z : Perm} (hz : InRank n z) (hd : 3 ≤ invCount n z) :
    (scaled hz).eval (-1) = 0 := by
  rw [scaled,eval_mul,specPoly_neg_one hz (by omega),mul_zero]

theorem w_top {n : ℕ} (hn : 29 ≤ n) :
    Top (invCount n (w n)) (C (normalizer n : ℝ) * keyH (w_rank hn)) (lower n) :=
  scaled_top _ (degree_large hn)
    ⟨scaled_zero _ (degree_large hn),(separation hn).1.ne',
      w_sample hn 1,w_sample hn 2,w_sample hn 3⟩

theorem g_top {n : ℕ} (hn : 29 ≤ n) :
    Top (invCount n (w n)+1) (C (normalizer n : ℝ) * keyH (g_rank hn)) (upper n) := by
  have hd : 3 ≤ invCount n (g n) := (degree_large hn).trans (by rw [g_length hn];omega)
  rw [← g_length hn]
  exact scaled_top _ hd
    ⟨scaled_zero _ hd,(separation hn).2.2.1.ne',
      g_sample hn 1,g_sample hn 2,g_sample hn 3⟩

lemma scale_interlacing {f g : ℝ[X]} {a : ℝ} (ha : a ≠ 0) (h : InterlacesUp f g) :
    InterlacesUp (C a * f) (C a * g) := by
  obtain ⟨hf,hg,u,b,v,hu,hv,hs⟩ := h
  refine ⟨(Splits.C a).mul hf,(Splits.C a).mul hg,u,b,v,?_,?_,hs⟩
  · rwa [roots_C_mul _ ha]
  rwa [roots_C_mul _ ha]

theorem no_interlacing {n : ℕ} (hn : 29 ≤ n) :
    ¬ InterlacesUp (keyH (w_rank hn)) (keyH (g_rank hn)) := by
  intro h
  exact not_interlaces_of_gap (degree_large hn) (w_top hn) (g_top hn) (positive_gap hn)
    (scale_interlacing (normalizer_ne n) h)

theorem degrees {n : ℕ} (hn : 29 ≤ n) :
    (keyH (w_rank hn)).natDegree + 1 = invCount n (w n) ∧
    (keyH (g_rank hn)).natDegree = invCount n (w n) := by
  have hx := (w_top hn).1
  have hy := (g_top hn).1
  rw [natDegree_C_mul (normalizer_ne n)] at hx hy
  have := degree_large hn
  omega

end
end KeyLab.Unbounded
