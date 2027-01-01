import GeoPoints
import Mathlib.Data.Int.Basic

namespace Geo

def minor (a b c d e f g h i : Int) : Int :=
  a*(e*i-f*h) - b*(d*i-f*g) + c*(d*h-e*g)

def det4 : Point → Point → Point → Point → Int
  | (a,b,c,d), (e,f,g,h), (i,j,k,l), (m,n,o,p) =>
    (a : Int)*minor f g h j k l n o p - (b : Int)*minor e g h i k l m o p +
    (c : Int)*minor e f h i j l m n p - (d : Int)*minor e f g i j k m n o

def volume : Tet → Nat
  | (a,b,c,d) => (det4 (pt a) (pt b) (pt c) (pt d)).natAbs

theorem volumes : (cells.map volume).sum = 216^4 ∧
    ∀ t ∈ cells, volume t ≠ 0 := by decide +kernel

#print axioms volumes
end Geo
