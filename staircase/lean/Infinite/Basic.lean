import Infinite.Core

/-! Simple pure operations used to combine and test the checked lists. -/
namespace KeyLab.Unbounded
noncomputable section
open Kernel Sparse

theorem batch_join {m : Nat} {x y : Tape} {a b : List Int}
    (hx : batch m x = a) (hy : batch m y = b) :
    batch m (.join x y) = addRows a b := by
  rw [← hx, ← hy]
  rfl

def value : List Int → Nat → Int :=
  List.rec (motive := fun _ => Nat → Int) (fun _ => 0)
    (fun a _ T i => Nat.casesOn (motive := fun _ => Int) i a T)

def separated (n : Nat) (a b c d v w : Int) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ v*w < (2 : Int)^n * (b*c-d*a)

instance (n : Nat) (a b c d v w : Int) : Decidable (separated n a b c d v w) := by
  unfold separated
  infer_instance

def tableTest (a b c d : List Int) (i : Nat) : Bool :=
  decide (separated (29+i) (value a (i+1)) (value b (i+1))
    (-value c (i+1)) (-value d (i+1)) (front (29+i) 1 leader) (front (29+i) 2 leader))

def checkRange (a b c d : List Int) : Bool :=
  (List.range 71).all fun i => forceN i (tableTest a b c d)

end
end KeyLab.Unbounded
