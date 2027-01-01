import Mathlib.Data.List.Basic

namespace Geo

abbrev Tri := Nat × Nat × Nat
abbrev Tet := Nat × Nat × Nat × Nat

/-- The two trisection points, in increasing edge orientation, have consecutive labels. -/
def edges : List Tri := [(0,1,4), (0,2,6), (0,3,8), (1,2,10), (1,3,12), (2,3,14)]

/-- Each record gives the corners and the label of the face center. -/
def sides : List Tet := [(0,1,2,16), (0,1,3,19), (0,2,3,22), (1,2,3,25)]

def first (a b : Nat) : Nat :=
  ((edges.find? fun e => e.1 == a && e.2.1 == b).getD (0,0,100)).2.2

def fan (o a b : Nat) : List Tri :=
  let p := first a b
  [(o,a,p), (o,p,p+1), (o,p+1,b)]

def patch : Tet → List Tri
  | (a,b,c,o) =>
    let p := first a b
    let v := o+1
    let w := o+2
    [(v,a,p), (v,o,p), (w,a,o), (w,o,v), (w,a,v)] ++
      (fan o a b).tail ++ fan o b c ++ fan o a c

def shell := sides.flatMap patch

def splitCone : Tri → List Tet
  | (a,b,c) =>
    if a == 4 then [(29,28,b,c), (29,a,b,c)] else
    if b == 4 then [(29,28,a,c), (29,a,b,c)] else
    if c == 4 then [(29,28,a,b), (29,a,b,c)] else [(28,a,b,c)]

def cells := shell.flatMap splitCone

def verts : Tet → List Nat
  | (a,b,c,d) => [a,b,c,d]

theorem generated : shell.length = 52 ∧ cells.length = 58 ∧
    cells.all (fun t => (verts t).all (· < 30)) = true := by decide +kernel

#print axioms generated
end Geo
