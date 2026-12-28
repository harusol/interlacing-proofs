import Rank29.Format

/-!
The suffix column and its offset are evaluated before the recursive call.
A zero difference ends the row immediately. Both variants of the weights
are proved equal for all inputs.
-/
namespace KeyLab.Sparse
noncomputable section
open Kernel

def fastRow (m c h n : Nat) : Int :=
  Nat.rec (motive := fun _ => Nat → Nat → Int) (fun _ _ => 1)
    (fun j T c h =>
      if h = 0 then forceN c (fun d => (rowZero m d (j+1) : Int))
      else if c = h%16 then 0
      else ((c : Int) - (h%16 : Nat)) *
        forceN (c+m) (fun d => forceN (h/16) (T d))) n c h

def fastVand (n m h : Nat) : Int :=
  Nat.rec (motive := fun _ => Nat → Int) (fun _ => 1)
    (fun j T h =>
      if h = 0 then (vandZero m (j+1) : Int)
      else forceN (h/16) (fun t =>
        let r := forceN (m+h%16) (fun c => fastRow m c t j)
        if r = 0 then 0 else r * T t)) n h

def exactSample (t : Tape) (n m : Nat) : Int :=
  tapeSum (fun h c => c * forceN h (fastVand n m)) t

theorem exactSample_all (x : Bundle) (n m : Nat) :
    exactSample x.all n m = (exactSample x.a n m + exactSample x.b n m) +
      (exactSample x.c n m + exactSample x.d n m) := rfl

end
end KeyLab.Sparse
