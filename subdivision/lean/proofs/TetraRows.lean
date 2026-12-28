import FiveLocal

namespace Tetra
open Five

/-- A row supported in the three interior columns of one block. -/
def triple (a b c : ℚ) (k : ℤ) : ℚ :=
  if k = 1 then a else if k = 2 then b else if k = 3 then c else 0

def row (H : Matrix (Fin 5) (Fin 3) ℚ) (r : Fin 5) : ℤ → ℚ :=
  triple (H r 0) (H r 0 + H r 1 + H r 2) (H r 2)

theorem spread_row (H : Matrix (Fin 5) (Fin 3) ℚ) (i j : ℤ) :
    Strip.spread H i j = row H (Spline.slot 5 i) (j - i / 5) := rfl

def tip (s B d x : ℚ) := (d+1)⁻¹ * (6*s+4*B+d-1-x)
def band (s B d x : ℚ) := tip s B d x + x + 1

variable {s B d c x : ℚ}

/-- The two central coefficients obtained by joining adjacent blocks. -/
theorem join_coeffs (h : Bounds s B d c x) :
    d * tip s B d x + band s B d x = 6*s+4*B+d ∧
    d * band s B d x + tip s B d x = 1+6*s+4*B+c := by
  have ht : (d+1) * tip s B d x = 6*s+4*B+d-1-x := by
    rw [tip, ← mul_assoc, mul_inv_cancel₀ (by linarith [h.hd]), one_mul]
  unfold band
  constructor <;> linarith only [ht, h.link]

theorem row_zero (hd : 1 ≤ d) :
    row (localH s B d x) 0 = triple (tip s B d x) (band s B d x) 1 := by
  have h : (d+1)⁻¹ * (d+1) = 1 := inv_mul_cancel₀ (by linarith)
  change triple (tip s B d x)
    (tip s B d x + (d+1)⁻¹ * ((d+1)*x) + (d+1)⁻¹ * (d+1)) ((d+1)⁻¹ * (d+1)) = _
  rw [← mul_assoc (d+1)⁻¹ (d+1) x, h, one_mul, band]

theorem row_four (hd : 1 ≤ d) :
    row (localH s B d x) 4 = triple 1 (band s B d x) (tip s B d x) := by
  have h : (d+1)⁻¹ * (d+1) = 1 := inv_mul_cancel₀ (by linarith)
  change triple ((d+1)⁻¹ * (d+1))
    ((d+1)⁻¹ * (d+1) + (d+1)⁻¹ * ((d+1)*x) + tip s B d x) (tip s B d x) = _
  rw [← mul_assoc (d+1)⁻¹ (d+1) x, h, one_mul, band]
  congr 1
  ring

theorem row_one (h : Bounds s B d c x) :
    row (localH s B d x) 1 = triple (1+3*s+3*B+d) (9*s+4*B+1+c) (B+d) := by
  change triple (1*(1+3*s+3*B+d))
    (1*(1+3*s+3*B+d) + 1*(6*s-2+(d-1)*x) + 1*(B+d)) (1*(B+d)) = _
  simp only [one_mul]
  congr 1
  linarith only [h.link]

theorem row_two (h : Bounds s B d c x) :
    row (localH s B d x) 2 = triple (s+2*B+d) (10*s+4*B+2+c) (s+2*B+d) := by
  change triple (1*(s+2*B+d))
    (1*(s+2*B+d) + 1*(8*s+(d-1)*x) + 1*(s+2*B+d)) (1*(s+2*B+d)) = _
  simp only [one_mul]
  congr 1
  linarith only [h.link]

theorem row_three (h : Bounds s B d c x) :
    row (localH s B d x) 3 = triple (B+d) (9*s+4*B+1+c) (1+3*s+3*B+d) := by
  change triple (1*(B+d))
    (1*(B+d) + 1*(6*s-2+(d-1)*x) + 1*(1+3*s+3*B+d)) (1*(1+3*s+3*B+d)) = _
  simp only [one_mul]
  congr 1
  linarith only [h.link]

end Tetra
