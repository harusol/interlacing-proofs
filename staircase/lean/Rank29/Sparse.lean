import KeyLab.Kernel

/-!
Finite linear combinations used for the rank-29 computation. All source data
is checked by reduction of equality tests. No bound on the coefficients of
the mathematical polynomials is assumed.
-/
namespace KeyLab.Sparse
open Kernel
noncomputable section

abbrev Term := Nat × Int
abbrev Table := List Term

/-- Merge the equal keys and discard their sum when it is zero. Correct as
a linear combination even on unsorted lists. -/
def merge : Table → Table → Table :=
  List.rec (motive := fun _ => Table → Table) id (fun a xs f =>
    List.rec (motive := fun _ => Table) (a :: xs) (fun b ys g =>
      if a.1 < b.1 then a :: f (b :: ys)
      else if b.1 < a.1 then b :: g
      else if a.2 + b.2 = 0 then f ys
      else (a.1, a.2 + b.2) :: f ys))

/-- Wrapper to keep the computational addition separate from list append. -/
structure Sparse where
  terms : Table

instance : Zero Sparse := ⟨⟨[]⟩⟩
instance : Add Sparse := ⟨fun x y => ⟨merge x.terms y.terms⟩⟩
instance : Neg Sparse := ⟨fun x => ⟨x.terms.map (fun a => (a.1, -a.2))⟩⟩

def single (c : Int) (h : Nat) : Sparse := ⟨[(h,c)]⟩

def scale (c : Int) (x : Sparse) : Sparse :=
  ⟨x.terms.map (fun a => (a.1,c*a.2))⟩

/-- Every block packs terms into a numeral with 56 bits per term.
The exponent key is the quotient by 2^16, and the coefficient is a
biased remainder. This is just a presentation of explicit finite sums. -/
inductive Tape where
  | block (count code : Nat)
  | join (left right : Tape)

def blockSum {M : Type} [Zero M] [Add M] (f : Nat → Int → M) (n code : Nat) : M :=
  Nat.rec (motive := fun _ => Nat → M) (fun _ => 0) (fun _ T t =>
    f (t / 65536 % 1099511627776) ((t % 65536 : Nat) - (32768 : Int)) +
      T (t / 72057594037927936)) n code

def tapeSum {M : Type} [Zero M] [Add M] (f : Nat → Int → M) : Tape → M :=
  Tape.rec (motive := fun _ => M) (blockSum f) (fun _ _ x y => x + y)

/-- List append suffices for the target side of an equality test. -/
structure Raw where
  terms : Table
instance : Zero Raw := ⟨⟨[]⟩⟩
instance : Add Raw := ⟨fun x y => ⟨x.terms ++ y.terms⟩⟩

def unpack (t : Tape) : Table := (tapeSum (fun h c => (⟨[(h,c)]⟩ : Raw)) t).terms

def safe (i : Nat) (t : Tape) : Bool :=
  (unpack t).all (fun e => decide (digit e.1 i < 15))

def inc (h i : Nat) := setPair h i (digit h i + 1) (digit h (i+1))

def combine (i h : Nat) (c : Int) : Sparse :=
  step i (single c) h + step i (single (-c)) (inc h i)

def iterate (i : Nat) (t : Tape) : Table :=
  (tapeSum (fun h c => forceN h (fun v => combine i v c)) t).terms

def verify (i : Nat) (x y : Tape) : Bool :=
  safe i x && (iterate i x == unpack y)

def start (a b c : Nat) (path : List Nat) : Table :=
  (triple scale a b c (run (single 1) path)).terms

def sample (t : Tape) (n m : Nat) : Int :=
  tapeSum (fun h c => c * forceN h (vandEval n m)) t

end
end KeyLab.Sparse
