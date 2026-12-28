import GeoVolume

namespace Geo

/-- 1000 times the rational lifting heights, translated by 100000. -/
def height (i : Nat) : Nat :=
  if i < 4 then 100000 else if i < 16 then 99000 else
  if i == 28 then 0 else if i == 29 then 49499 else
  match (i-16)%3 with
  | 0 => 90000
  | 1 => 96300
  | _ => 95430

abbrev Plane := Int × Int × Int × Int

def dot : Plane → Point → Int
  | (a,b,c,d), (x,y,z,w) => a*x + b*y + c*z + d*w

def col (t : Tet) (f : Nat → Nat) : Point :=
  (f t.1, f t.2.1, f t.2.2.1, f t.2.2.2)

/-- Coefficients scaled by the unsigned determinant. Only the resulting inequalities matter. -/
def plane (t : Tet) : Plane :=
  let a := col t fun i => (pt i).1
  let b := col t fun i => (pt i).2.1
  let c := col t fun i => (pt i).2.2.1
  let d := col t fun i => (pt i).2.2.2
  let h := col t height
  let s := if det4 a b c d < 0 then (-1 : Int) else 1
  (s*det4 h b c d, s*det4 a h c d, s*det4 a b h d, s*det4 a b c h)

def gap (t : Tet) (i : Nat) := (volume t : Int) * height i - dot (plane t) (pt i)

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

theorem lower : ∀ t ∈ cells, ∀ i ∈ List.range 30,
    if i ∈ verts t then gap t i = 0 else gap t i > 0 := by decide +kernel

#print axioms lower
end Geo
