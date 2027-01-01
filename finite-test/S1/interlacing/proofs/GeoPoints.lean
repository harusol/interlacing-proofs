import GeoCells

namespace Geo

/-- Integer barycentric coordinates with common denominator 216. -/
abbrev Point := Nat × Nat × Nat × Nat

def unit (i : Nat) : Point :=
  (if i == 0 then 216 else 0, if i == 1 then 216 else 0,
   if i == 2 then 216 else 0, if i == 3 then 216 else 0)

def third : Point → Point → Point → Point
  | (a,b,c,d), (e,f,g,h), (i,j,k,l) =>
    ((a+e+i)/3, (b+f+j)/3, (c+g+k)/3, (d+h+l)/3)

def edgePts : Tri → List Point
  | (i,j,_) => [third (unit i) (unit i) (unit j), third (unit i) (unit j) (unit j)]

def sidePts : Tet → List Point
  | (i,j,k,_) =>
    let a := unit i
    let o := third a (unit j) (unit k)
    let v := third a o (third a a (unit j))
    [o, v, third a o v]

def points := ([0,1,2,3].map unit) ++ edges.flatMap edgePts ++ sides.flatMap sidePts ++
  [(54,54,54,54), (99,63,27,27)]

def pt (i : Nat) := points[i]?.getD (0,0,0,0)

def coord : Point → Nat → Nat
  | (a,b,c,d), i => [a,b,c,d][i]?.getD 0

def base : List Nat := [0,1,2,3]

def support (i : Nat) := base.filter fun j => coord (pt i) j != 0

theorem simplex : points.length = 30 ∧ points.Nodup ∧
    points.all (fun p => p.1 + p.2.1 + p.2.2.1 + p.2.2.2 == 216) = true := by
  decide +kernel

#print axioms simplex
end Geo
