import Rank29.Fast
import Rank29.Grouped

namespace KeyLab.Sparse
noncomputable section
open Kernel

theorem fastRow_eq (m c h n : ℕ) : fastRow m c h n = rowEval m c h n := by
  induction n generalizing c h with
  | zero => rfl
  | succ n ih =>
    change (if h=0 then forceN c (fun d => (rowZero m d (n+1) : ℤ))
      else if c=h%16 then 0
      else ((c : ℤ) - (h%16 : ℕ)) *
        forceN (c+m) (fun d => forceN (h/16) (fun b => fastRow m d b n))) =
      (if h=0 then forceN c (fun d => (rowZero m d (n+1) : ℤ))
      else ((c : ℤ) - (h%16 : ℕ)) * rowEval m (c+m) (h/16) n)
    simp only [forceN_eq, ih]
    split <;> first | rfl | split
    · rename_i he
      simp [he]
    rfl

theorem fastVand_eq (n m h : ℕ) : fastVand n m h = vandEval n m h := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    change (if h=0 then (vandZero m (n+1) : ℤ)
      else forceN (h/16) (fun t =>
        let r := forceN (m+h%16) (fun c => fastRow m c t n)
        if r=0 then 0 else r * fastVand n m t)) =
      (if h=0 then (vandZero m (n+1) : ℤ)
      else rowEval m (m+h%16) (h/16) n * vandEval n m (h/16))
    simp only [forceN_eq, fastRow_eq, ih]
    split <;> first | rfl | split
    · rename_i he
      simp [he]
    rfl

theorem sample_fast (t : Tape) (n m : ℕ) :
    exactSample t n m = sample t n m := by
  simp only [exactSample, sample, forceN_eq, fastVand_eq]

end
end KeyLab.Sparse
