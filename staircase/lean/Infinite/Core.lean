import Rank29.Fast

/-!
Pure evaluations used for the family with seven initial fixed positions
in the complement. The ten-digit column of a Vandermonde matrix suffices.
-/
namespace KeyLab.Unbounded
noncomputable section
open Kernel Sparse

def leader : Nat := 151182848819
def runner : Nat := 82463372083

def column (n m h : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 1
    (fun j t => t * (m*(n-j) + digit h j)) 10

def front (n m h : Nat) : Int :=
  let w := fastVand 10 m h
  if w = 0 then 0 else w *
    (Nat.rec (motive := fun _ => Nat) 1
      (fun j r => r * column (10+j) m h) (n-10) : Nat)

def residual (h : Nat) (v : Int) : Int :=
  if h = leader ∨ h = runner then 0 else (v.natAbs : Int)

def build (m h count n : Nat) (v : Int) : List Int :=
  Nat.rec (motive := fun _ => Nat → Int → List Int) (fun _ x => [residual h x])
    (fun _ T k x => x :: forceN (k+1) (fun j => T j (x * column k m h))) count n v

def row (m h : Nat) (c : Int) : List Int :=
  let x := c * front 29 m h
  if x = 0 then [] else (x.natAbs : Int) :: build m h 71 29 x

def addRows : List Int → List Int → List Int :=
  List.rec (motive := fun _ => List Int → List Int) id (fun x xs T ys =>
    List.casesOn (motive := fun _ => List Int) ys (x :: xs) (fun y rest => (x+y) :: T rest))

structure Vector where
  entries : List Int

instance : Zero Vector := ⟨⟨[]⟩⟩
instance : Add Vector := ⟨fun x y => ⟨addRows x.entries y.entries⟩⟩

def batch (m : Nat) (t : Tape) : List Int :=
  (tapeSum (fun h c => forceN h (fun a => (⟨row m a c⟩ : Vector))) t).entries

def third (t : Tape) : Nat :=
  tapeSum (fun h c => c.natAbs * forceN h (fun z => (fastVand 29 3 z).natAbs)) t

def coeff (t : Tape) (a : Nat) : Int :=
  tapeSum (fun h c => if h = a then c else 0) t

def thin (h : Nat) : Bool :=
  (List.range 4).any fun i => (List.range 4).any fun j =>
    decide (i < j ∧ digit h i < 3 ∧ digit h j < 3)

def supported (h : Nat) : Bool :=
  decide (h < 16^10) &&
  ((List.range 10).all fun i => decide (digit h i ≤ digit leader i)) &&
  (decide (h = leader ∨ h = runner) || thin h)

def valid (t : Tape) : Bool := (unpack t).all fun a => forceN a.1 supported

def lefter : Tape → Tape :=
  Tape.rec (motive := fun _ => Tape) Tape.block (fun x _ _ _ => x)

def righter : Tape → Tape :=
  Tape.rec (motive := fun _ => Tape) Tape.block (fun _ y _ _ => y)

end
end KeyLab.Unbounded
