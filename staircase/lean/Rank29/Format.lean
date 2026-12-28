import Rank29.Sparse

/-!
Four independent chunks bound the peak memory used by any one kernel
reduction. A separate test checks the single change of grouping.
-/
namespace KeyLab.Sparse
noncomputable section

def ordered (t : Tape) : Table :=
  (tapeSum (fun h c => single c h) t).terms

structure Bundle where
  a : Tape
  b : Tape
  c : Tape
  d : Tape

def Bundle.all (x : Bundle) : Tape := .join (.join x.a x.b) (.join x.c x.d)

def check4 (i : Nat) (x y : Bundle) : Prop :=
  verify i x.a y.a = true ∧ verify i x.b y.b = true ∧
  verify i x.c y.c = true ∧ verify i x.d y.d = true

theorem sample_all (x : Bundle) (n m : Nat) :
    sample x.all n m = (sample x.a n m + sample x.b n m) +
      (sample x.c n m + sample x.d n m) := rfl

end
end KeyLab.Sparse
