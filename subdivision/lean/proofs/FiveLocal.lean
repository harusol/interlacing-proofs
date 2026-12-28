import FiveBounds

namespace Five
open Spline

def top (s B d x : ℚ) : Row :=
  ⟨6*s+4*B+d-1-x,(d+1)*x,d+1⟩
def inner (s B d x : ℚ) : Row :=
  ⟨1+3*s+3*B+d,6*s-2+(d-1)*x,B+d⟩
def mid (s B d x : ℚ) : Row :=
  ⟨s+2*B+d,8*s+(d-1)*x,s+2*B+d⟩

def weight (d : ℚ) (i : Fin 5) : ℚ :=
  if i = 0 ∨ i = 4 then (d+1)⁻¹ else 1

def localH (s B d x : ℚ) : Matrix (Fin 5) (Fin 3) ℚ :=
  Matrix.of fun i j => weight d i *
    panelMatrix (top s B d x) (inner s B d x) (mid s B d x) i j

variable {s B d c x : ℚ}

theorem local_tn (h : Bounds s B d c x) : TN (localH s B d x) := by
  have hs := h.hs
  have hb := h.hb
  have hd := h.hd
  have hx := h.xpos
  have hi := h.xmax
  have hx' := mul_nonneg (sub_nonneg.mpr hd) hx.le
  have hd' : 0 < d+1 := by linarith
  have h0 : Pos (top s B d x) := by
    exact ⟨by dsimp [top]; linarith, mul_pos hd' hx, hd'⟩
  have h1 : Pos (inner s B d x) := by
    unfold Pos
    dsimp [inner]
    constructor
    · linarith
    constructor <;> linarith
  have h2 : Pos (mid s B d x) := by
    unfold Pos
    dsimp [mid]
    constructor
    · linarith
    constructor <;> linarith
  have h01 : Pair (top s B d x) (inner s B d x) := by
    apply pair_of_step h1 <;> dsimp [top,inner]
    · linarith
    · linarith
    · linarith
    · linarith only [mul_le_mul_of_nonneg_left h.lower hd'.le]
  have h12 : Pair (inner s B d x) (mid s B d x) := by
    apply pair_of_step h2 <;> dsimp [inner,mid]
    · linarith
    · linarith
    · linarith
    · linarith only [h.last_pair]
  apply scale_rows _ (weight d)
  · intro i
    unfold weight
    split
    · exact inv_nonneg.mpr hd'.le
    · exact zero_le_one
  apply panel_tn _ _ _ h0 h1 h2 h01 h12 rfl _ _
    (3*s+B-2-x) (B-1) (2*s+B+1) (s+B)
  all_goals try dsimp [top,inner,mid,Row.mass]
  all_goals first | ring1 | linarith [h.upper]

#print axioms local_tn
end Five
