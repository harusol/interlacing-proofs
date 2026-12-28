import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace General

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℤ

def total (s B d c : ℤ) := 2 + 12*s + 8*B + 2*d + c

def low (s B d c : ℤ) := (B+1)*(c-2*(d-1)) - (6*s-2)*(d-1)

def high (s B d c : ℤ) := (d-1)*(3*s^2+(2*s-2)*B+1) - (s+B)*(c-2*(d-1))

def allowed (s B d c : ℤ) : Prop :=
  1 ≤ s ∧ 1 ≤ B ∧ 1 ≤ d ∧ 0 ≤ low s B d c ∧ 0 ≤ high s B d c

def table (s B d c : ℤ) : Mat 5 :=
  let f := 6*s+4*B+d
  let e := 1+6*s+4*B+c
  let a := 1+3*s+3*B+d
  let b := B+d
  let g := 9*s+4*B+1+c
  let t := s+2*B+d
  !![1,f,e,d,0; 0,a,g,b,0; 0,t,10*s+4*B+2+c,t,0; 0,b,g,a,0; 0,d,e,f,1]

def lace (M : Mat 5) : Matrix ℤ ℤ ℤ := fun i j =>
  let k := j - i/5
  if h : 0 ≤ k ∧ k < 5 then M ⟨(i%5).toNat, by omega⟩ ⟨k.toNat, by omega⟩ else 0

def sub {n : ℕ} (s B d c : ℤ) (I J : Fin n → ℤ) : Mat n :=
  (lace (table s B d c)).submatrix I J

variable (s B d c : ℤ)

def tri (a b c d e f g h i : ℤ) := a*e*i - a*f*h - b*d*i + b*f*g + c*d*h - c*e*g

lemma expand (a b c d e f g h i j k l m n o p : ℤ) :
    (!![a,b,c,d;e,f,g,h;i,j,k,l;m,n,o,p] : Mat 4).det =
      a * tri f g h j k l n o p - b * tri e g h i k l m o p +
      c * tri e f h i j l m n p - d * tri e f g i j k m n o := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply]
  change (-1:ℤ)^0 * a * tri f g h j k l n o p + (-1:ℤ)^1 * b * tri e g h i k l m o p +
      (-1:ℤ)^2 * c * tri e f h i j l m n p + (-1:ℤ)^3 * d * tri e f g i j k m n o = _
  ring

theorem cross_formula (a b g e f : ℤ) :
    (!![b,g,a,0;d,e,f,1;1,f,e,d;0,a,g,b] : Mat 4).det =
      (b*(e+f)-(d+1)*(g+a)) * (b*(e-f)-(d-1)*(g-a)) := by
  rw [expand]
  unfold tri
  ring

theorem cross_det : (sub s B d c ![3,4,5,6] ![1,2,3,4]).det =
    total s B d c * (B-1) * low s B d c := by
  let f := 6*s+4*B+d
  let e := 1+6*s+4*B+c
  let a := 1+3*s+3*B+d
  let b := B+d
  let g := 9*s+4*B+1+c
  have he : sub s B d c ![3,4,5,6] ![1,2,3,4] =
      !![b,g,a,0;d,e,f,1;1,f,e,d;0,a,g,b] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [he, cross_formula]
  apply congrArg₂ (· * ·) <;> dsimp [total, low, a, b, e, f, g] <;> ring

set_option maxHeartbeats 900000 in
theorem high_det : (sub s B d c ![-1,0,1,2] ![0,1,2,3]).det =
    total s B d c * high s B d c := by
  let f := 6*s+4*B+d
  let e := 1+6*s+4*B+c
  let a := 1+3*s+3*B+d
  let b := B+d
  let g := 9*s+4*B+1+c
  let t := s+2*B+d
  let h := 10*s+4*B+2+c
  have he : sub s B d c ![-1,0,1,2] ![0,1,2,3] =
      !![d,e,f,1;1,f,e,d;0,a,g,b;0,t,h,t] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [he, expand]
  dsimp [tri, total, high, a, b, e, f, g, t, h]
  ring

def U := (sub s B d c ![-1,0,1] ![0,2,3]).det
def V := (sub s B d c ![-1,0,1] ![0,1,3]).det

theorem join_dets : U s B d c + V s B d c = total s B d c * (B-1)*(d-1) ∧
    U s B d c - V s B d c = (d+1)*low s B d c := by
  let f := 6*s+4*B+d
  let e := 1+6*s+4*B+c
  let a := 1+3*s+3*B+d
  let b := B+d
  let g := 9*s+4*B+1+c
  have hu : U s B d c = tri d f 1 1 e d 0 g b := by
    unfold U
    rw [Matrix.det_fin_three]
    rfl
  have hv : V s B d c = tri d e 1 1 f d 0 a b := by
    unfold V
    rw [Matrix.det_fin_three]
    rfl
  rw [hu, hv]
  dsimp [tri, total, low, a, b, e, f, g]
  constructor <;> ring

def W := (sub s B d c ![1,2] ![2,3]).det
def Z := (sub s B d c ![1,2] ![1,3]).det

theorem inner_dets :
    (sub s B d c ![2,3,6,7] ![1,2,3,4]).det = W s B d c ^ 2 - Z s B d c ^ 2 ∧
    W s B d c - Z s B d c = (s+B)*(6*s+c-2*d)-(2*s+2)*(B+d) := by
  let a := 1+3*s+3*B+d
  let b := B+d
  let g := 9*s+4*B+1+c
  let t := s+2*B+d
  let h := 10*s+4*B+2+c
  have he : sub s B d c ![2,3,6,7] ![1,2,3,4] =
      !![t,h,t,0;b,g,a,0;0,a,g,b;0,t,h,t] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hw : W s B d c = g*t - b*h := by
    unfold W
    rw [Matrix.det_fin_two]
    rfl
  have hz : Z s B d c = a*t - b*t := by
    unfold Z
    rw [Matrix.det_fin_two]
    rfl
  rw [he, expand, hw, hz]
  constructor
  · unfold tri
    ring
  · dsimp [a,b,h,t,g]
    ring

theorem conclude (hs : 0 ≤ s) (hb : 0 ≤ B) (hd : 1 ≤ d) (hf : 0 < total s B d c)
    (hu : 0 ≤ U s B d c) (hv : 0 ≤ V s B d c)
    (hw : 0 ≤ W s B d c) (hwz : 0 ≤ W s B d c ^ 2 - Z s B d c ^ 2)
    (hl : 0 ≤ total s B d c * (B-1) * low s B d c)
    (hh : 0 ≤ total s B d c * high s B d c)
    (hb0 : 0 ≤ (B+d)*(1+6*s+4*B+c) - (9*s+4*B+1+c)*d) :
    allowed s B d c := by
  have hhi : 0 ≤ high s B d c := nonneg_of_mul_nonneg_right hh hf
  have hw' : 0 ≤ (s+B)*(6*s+c-2*d)-(2*s+2)*(B+d) := by
    rw [← (inner_dets s B d c).2]
    by_contra! h
    nlinarith only [hwz, mul_pos (show 0 < Z s B d c - W s B d c by omega)
      (show 0 < Z s B d c + W s B d c by omega)]
  have hs' : 1 ≤ s := by
    by_contra! h
    have h0 : s = 0 := by omega
    rw [h0] at hw' hhi
    unfold high at hhi
    nlinarith only [hw', hhi, hd, hb, mul_nonneg hb (show 0 ≤ d by omega)]
  obtain ⟨h1,h2⟩ := join_dets s B d c
  have hzero (he : B = 1 ∨ d = 1) : low s B d c = 0 := by
    have huv : U s B d c + V s B d c = 0 := by
      rw [h1]
      rcases he with h | h <;> rw [h] <;> ring
    have hm : (d+1)*low s B d c = 0 := by omega
    exact (mul_eq_zero.mp hm).resolve_left (by omega)
  have hb' : 1 ≤ B := by
    by_contra! h
    have h0 : B = 0 := by omega
    have he : d = 1 := by
      by_contra! h1'
      have hn : total s B d c * (B-1) * (d-1) < 0 :=
        mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hf (by omega)) (by omega)
      omega
    have hh0 := hzero (.inr he)
    unfold low at hh0
    rw [he,h0] at hh0 hb0
    linarith only [hh0,hb0,hs']
  refine ⟨hs', hb', hd, ?_, hhi⟩
  by_cases h : B = 1
  · exact le_of_eq (hzero (.inl h)).symm
  · exact nonneg_of_mul_nonneg_right hl (mul_pos hf (by omega))

/-- Only minors of orders at most four are assumed. -/
def TN4 (M : Mat 5) : Prop :=
  ∀ (n : ℕ), n ≤ 4 → ∀ I J : Fin n → ℤ, StrictMono I → StrictMono J →
    0 ≤ ((lace M).submatrix I J).det

theorem necessary (hs : 0 ≤ s) (hb : 0 ≤ B) (hd : 0 ≤ d)
    (hf : 0 < total s B d c) (ht : TN4 (table s B d c)) : allowed s B d c := by
  have minor {n : ℕ} (I J : Fin n → ℤ) (h : n ≤ 4)
      (hi : StrictMono I) (hj : StrictMono J) : 0 ≤ (sub s B d c I J).det :=
    ht n h I J hi hj
  have hd' : 1 ≤ d := by
    have hm := minor ![4,5] ![1,4] (by decide) (by decide) (by decide)
    rw [Matrix.det_fin_two] at hm
    change 0 ≤ d*d-1*1 at hm
    by_contra! h
    rw [show d = 0 by omega] at hm
    norm_num at hm
  apply conclude s B d c hs hb hd' hf
  · exact minor ![-1,0,1] ![0,2,3] (by decide) (by decide) (by decide)
  · exact minor ![-1,0,1] ![0,1,3] (by decide) (by decide) (by decide)
  · exact minor ![1,2] ![2,3] (by decide) (by decide) (by decide)
  · rw [← (inner_dets s B d c).1]
    exact minor _ _ (by decide) (by decide) (by decide)
  · rw [← cross_det]
    exact minor _ _ (by decide) (by decide) (by decide)
  · rw [← high_det]
    exact minor _ _ (by decide) (by decide) (by decide)
  · have hm := minor ![3,4] ![1,2] (by decide) (by decide) (by decide)
    rw [Matrix.det_fin_two] at hm
    exact hm

#print axioms necessary
#print axioms conclude
#print axioms cross_det
#print axioms high_det
#print axioms join_dets
#print axioms inner_dets
end General
