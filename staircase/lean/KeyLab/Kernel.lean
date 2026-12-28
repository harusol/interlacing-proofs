import Init

/-!
Integer evaluator. This file deliberately imports only Init. All optimizations
are proved correct in the accompanying mathlib modules. The numerical lemmas
use kernel reduction on small subtotals.
-/
namespace KeyLab.Kernel
noncomputable section

/-- One hexadecimal digit per exponent, least significant first. -/
def push (a h : Nat) : Nat := a + 16*h
def digit (h i : Nat) : Nat := h / (16^i) % 16

/-- Replace digits i and i+1. -/
def setPair (h i a b : Nat) : Nat :=
  h % 16^i + 16^i * push a (push b (h / 16^(i+2)))

/-- Extensionally equal to f v. Matching v first improves kernel sharing. -/
def forceN {α : Type} (v : Nat) (f : Nat → α) : α :=
  Nat.rec (f 0) (fun n _ => f (n+1)) v

def total {M : Type} [Zero M] [Add M] (n : Nat) (f : Nat → M) : M :=
  Nat.rec (motive := fun _ => M) 0 (fun j r => r + f j) n

def step {M : Type} [Zero M] [Add M] [Neg M] (i : Nat) (T : Nat → M) (h : Nat) : M :=
  let a := digit h i
  let b := digit h (i+1)
  let go := fun j => forceN (setPair h i j (a+b-j)) T
  if a ≤ b then total (b+1-a) (fun k => go (a+k))
  else -total (a-1-b) (fun k => go (b+1+k))

/-- The word is in order of application, innermost operator first. -/
def run {M : Type} [Zero M] [Add M] [Neg M] (base : Nat → M) (path : List Nat) : Nat → M :=
  List.rec (motive := fun _ => Nat → M) base (fun i _ T => step i T) path

/-- Fast path for an all-zero suffix of the exponent vector. -/
def rowZero (m c n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 1 (fun j v => (c+j*m)*v) n

def rowEval (m c h n : Nat) : Int :=
  Nat.rec (motive := fun _ => Nat → Nat → Int) (fun _ _ => 1)
    (fun j T c h => if h=0 then forceN c (fun d => (rowZero m d (j+1) : Int)) else
      ((c : Int) - (h%16 : Nat)) * T (c+m) (h/16)) n c h

def vandZero (m n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 1 (fun j v => rowZero m m j * v) n

def vandEval (n m h : Nat) : Int :=
  Nat.rec (motive := fun _ => Nat → Int) (fun _ => 1)
    (fun j T h => if h=0 then (vandZero m (j+1) : Int) else
      rowEval m (m+h%16) (h/16) j * T (h/16)) n h

def choose (d j : Nat) : Nat :=
  if j ≤ d then rowZero 1 1 d / (rowZero 1 1 j * rowZero 1 1 (d-j)) else 0

def weight (d j : Nat) : Int := (-1 : Int)^j * choose d j

def slice {M : Type} [Zero M] [Add M] (scale : Int → M → M) (b c : Nat)
    (f : Nat → M) (x : Nat) : M :=
  total (b+1) fun y => scale (weight b y) <|
    total (c+1) fun z => scale (weight c z) <| f (push x (push y z))

def triple {M : Type} [Zero M] [Add M] (scale : Int → M → M) (a b c : Nat)
    (f : Nat → M) : M :=
  total (a+1) fun x => scale (weight a x) (slice scale b c f x)

def result (n m a b c : Nat) (path : List Nat) : Int :=
  triple (· * ·) a b c (run (vandEval n m) path)

end
end KeyLab.Kernel
