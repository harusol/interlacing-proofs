import SplineInsertion
import SplineLace
import Mathlib.Data.Rat.Cast.Order

namespace Strip
open Spline

def spread (H : Matrix (Fin 5) (Fin 3) ℚ) : Matrix ℤ ℤ ℚ := fun i j =>
  let v := H (slot 5 i)
  let k := j - i / 5
  if k = 1 then v 0 else if k = 2 then v 0 + v 1 + v 2 else if k = 3 then v 2 else 0

def join (d : ℚ) (G : Matrix ℤ ℤ ℚ) : Matrix ℤ ℤ ℚ := fun i j =>
  if i % 5 = 4 then d * G i j + G (i+1) j
  else if i % 5 = 0 then G (i-1) j + d * G i j
  else G i j

end Strip
