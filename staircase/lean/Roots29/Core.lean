import Rank29.Fast

/-!
Only Init and the pure rank-29 evaluator are used here. The data for the
full polynomials and the rational separators are checked by the kernel.
-/
namespace KeyLab.Full
noncomputable section
open Sparse Kernel

abbrev Coefs := List Int
abbrev Point := Nat × Nat

/-- Index range [lo, lo+count). -/
def checks (f : Nat → Bool) (lo count : Nat) : Bool :=
  Nat.rec (motive := fun _ => Bool) true
    (fun i prev => prev && forceN (lo+i) f) count

/-- Ascending coefficients. -/
def horner (x : Nat) : Coefs → Int :=
  List.rec (motive := fun _ => Int) 0 (fun c _ t => c + (x : Int)*t)

def mass (t : Tape) : Nat := tapeSum (fun _ c => c.natAbs) t

def bounded (v : Coefs) (b : Nat) : Bool := v.all (fun c => decide (c.natAbs ≤ b))

def item {M : Type} (xs : List M) (i : Nat) (fallback : M) : M :=
  List.rec (motive := fun _ => Nat → M) (fun _ => fallback)
    (fun a _ t j => Nat.casesOn (motive := fun _ => M) j a t) xs i

/-- The values V[d],V[d−1],…,V[0] are stored in this order. -/
def testValue (a : Coefs) (s : Int) (v : Coefs) (d i : Nat) : Bool :=
  horner i a == s * item v (d-i) 0

def dot (d : Nat) (v : Coefs) (k : Nat) : Int :=
  List.rec (motive := fun _ => Nat → Int) (fun _ => 0)
    (fun c _ t i => weight (d+1) i * c + forceN (i+1) t) v k

def testCoeff (v h : Coefs) (d i : Nat) : Bool :=
  item h i 0 == dot d (v.drop i) 0

/-- Positive and negative parts of a denominator-cleared Horner sum.
The accompanying proof checks positivity of the input coefficients. -/
def components (p q : Nat) : Coefs → Nat × Nat × Nat :=
  List.rec (motive := fun _ => Nat × Nat × Nat) (0,0,1)
    (fun c _ t => (c.natAbs*t.2.2 + p*t.2.1, p*t.1, q*t.2.2))

def signedAt (h : Coefs) (x : Point) : Int :=
  forceN x.1 (fun p => forceN x.2 (fun q =>
    let r := components p q h
    (r.1 : Int) - (r.2.1 : Int)))

def opposite (x y : Int) : Bool :=
  (decide (x < 0) && decide (0 < y)) || (decide (y < 0) && decide (0 < x))

def interval (h : Coefs) (x y : Point) : Bool :=
  decide (0 < x.2) && decide (0 < y.2) && decide (x.1*y.2 < y.1*x.2) &&
    opposite (signedAt h x) (signedAt h y)

def testRoot (h : Coefs) (grid : List Point) (i : Nat) : Bool :=
  interval h (item grid i (0,0)) (item grid (i+1) (0,0))

/-- The two last positions are the reversal of the interlacing prediction. -/
def lowerSlot (i : Nat) : Bool :=
  if i < 793 then i%2 == 1 else i == 794

def testPair (f g : Coefs) (grid : List Point) (i : Nat) : Bool :=
  if lowerSlot i then testRoot f grid i else testRoot g grid i

def first : Tape → Tape :=
  Tape.rec (motive := fun _ => Tape) Tape.block (fun x _ _ _ => x)

def second : Tape → Tape :=
  Tape.rec (motive := fun _ => Tape) Tape.block (fun _ y _ _ => y)

def plus : Coefs → Coefs → Coefs :=
  List.rec (motive := fun _ => Coefs → Coefs) id
    (fun x xs f ys => List.casesOn (motive := fun _ => Coefs) ys (x::xs)
      (fun y t => (x+y) :: f t))

def radix : Nat := 2^2304
def cap : Nat := 2^2300
def tailScale : Int := (vandZero 1 19 : Int)
def original (a : Coefs) := List.replicate 171 (0 : Int) ++ a.map (fun z => tailScale*z)
def packed (t : Tape) (a : Coefs) : Prop :=
  exactSample t 29 radix = ((radix^171 : Nat) : Int) * tailScale * horner radix a

end
end KeyLab.Full
