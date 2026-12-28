import Infinite.Vand

/-!
The list associated with a tape stores the initial absolute mass, the
71 signed evaluations at ranks 29,...,99, and the residual absolute mass
at rank 100. Positions beyond the list have value zero.
-/
namespace KeyLab.Unbounded
noncomputable section
open Kernel Sparse

lemma value_nil (i : ℕ) : value [] i = 0 := rfl
lemma value_first (x : ℤ) (xs : List ℤ) : value (x::xs) 0 = x := rfl
lemma value_succ (x : ℤ) (xs : List ℤ) (i : ℕ) :
    value (x::xs) (i+1) = value xs i := rfl

lemma value_add (a b : List ℤ) (i : ℕ) :
    value (addRows a b) i = value a i + value b i := by
  induction a generalizing b i with
  | nil => exact (zero_add _).symm
  | cons x a ih =>
    cases b with
    | nil => exact (add_zero _).symm
    | cons y b =>
      cases i with
      | zero => rfl
      | succ i => exact ih b i

lemma batch_value (m i : ℕ) (t : Tape) :
    value (batch m t) i = tapeSum (fun h c => value (row m h c) i) t := by
  have ha (x y : Vector) :
      value (x+y).entries i = value x.entries i + value y.entries i :=
    value_add _ _ _
  rw [batch,tape_map (fun a : Vector => value a.entries i) rfl ha]
  simp only [forceN_eq]

lemma build_entry {n k i : ℕ} (hn : 10 ≤ n) (hi : i < k) (m h : ℕ) (c : ℤ) :
    value (build m h k n (c * front n m h)) i = c * front (n+i) m h := by
  induction k generalizing n i with
  | zero => omega
  | succ k ih =>
    cases i with
    | zero => rfl
    | succ i =>
      change value (forceN (n+1) (fun j =>
        build m h k j (c * front n m h * (column n m h : ℤ)))) i = _
      rw [forceN_eq,mul_assoc,← front_step hn,ih (by omega) (by omega)]
      congr 2
      omega

lemma build_end {n : ℕ} (hn : 10 ≤ n) (k m h : ℕ) (c : ℤ) :
    value (build m h k n (c * front n m h)) k = residual h (c * front (n+k) m h) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    change value (forceN (n+1) (fun j =>
      build m h k j (c * front n m h * (column n m h : ℤ)))) k = _
    rw [forceN_eq,mul_assoc,← front_step hn,ih (by omega),
      show n+1+k = n+(k+1) by omega]

lemma build_zero (k n m h i : ℕ) :
    value (build m h k n 0) i = 0 := by
  induction k generalizing n i with
  | zero =>
    cases i with
    | zero => change residual h 0 = 0; simp [residual]
    | succ i => rfl
  | succ k ih =>
    cases i with
    | zero => rfl
    | succ i =>
      change value (forceN (n+1) (fun j =>
        build m h k j (0 * (column n m h : ℤ)))) i = 0
      rw [forceN_eq,zero_mul,ih]

lemma initial_row (m h : ℕ) (c : ℤ) :
    value (row m h c) 0 = |c * front 29 m h| := by
  unfold row
  dsimp only
  split
  · rename_i e
    rw [e,value_nil,abs_zero]
  rw [value_first,Int.natCast_natAbs]

lemma row_succ (m h i : ℕ) (c : ℤ) :
    value (row m h c) (i+1) =
      value (build m h 71 29 (c * front 29 m h)) i := by
  unfold row
  dsimp only
  split
  · rename_i e
    rw [e,value_nil,build_zero]
  rfl

theorem initial_value (t : Tape) (m : ℕ) :
    value (batch m t) 0 = tapeSum (fun h c => |c * front 29 m h|) t := by
  rw [batch_value]
  simp only [initial_row]

theorem sample_value (t : Tape) (m : ℕ) {i : ℕ} (hi : i < 71) :
    value (batch m t) (i+1) = tapeSum (fun h c => c * front (29+i) m h) t := by
  rw [batch_value]
  simp only [row_succ,build_entry (by decide : 10 ≤ 29) hi]

theorem last_value (t : Tape) (m : ℕ) :
    value (batch m t) 72 = tapeSum (fun h c => residual h (c * front 100 m h)) t := by
  rw [batch_value]
  simp only [row_succ,build_end (by decide : 10 ≤ 29)]

end
end KeyLab.Unbounded
