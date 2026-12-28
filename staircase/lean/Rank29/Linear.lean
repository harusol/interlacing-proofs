import Rank29.Sparse
import KeyLab.Continuation

/-!
An elementary semantics for the sparse addition and the finite data format.
No ordering invariant is needed. The output is a linear combination with the
same value for every assignment of its keys.
-/
namespace KeyLab.Sparse
noncomputable section
open Kernel

section Generic
variable {B C : Type} [Zero B] [Add B] [Zero C] [Add C]
  (F : B → C) (hz : F 0 = 0) (ha : ∀ x y, F (x+y) = F x + F y)

lemma blockSum_succ (f : ℕ → ℤ → B) (n t : ℕ) :
    blockSum f (n+1) t =
      f (t / 65536 % 1099511627776) ((t % 65536 : ℕ) - (32768 : ℤ)) +
      blockSum f n (t / 72057594037927936) := rfl

include hz ha

lemma block_map (f : ℕ → ℤ → B) (n t : ℕ) :
    F (blockSum f n t) = blockSum (fun h c => F (f h c)) n t := by
  induction n generalizing t with
  | zero => exact hz
  | succ n ih =>
    rw [blockSum_succ, blockSum_succ, ha, ih]

lemma tape_map (f : ℕ → ℤ → B) (t : Tape) :
    F (tapeSum f t) = tapeSum (fun h c => F (f h c)) t := by
  induction t with
  | block n v => exact block_map F hz ha f n v
  | join x y hx hy =>
    change F (tapeSum f x + tapeSum f y) = _ + _
    rw [ha, hx, hy]
    rfl

lemma total_map (f : ℕ → B) (n : ℕ) :
    F (total n f) = total n (fun i => F (f i)) := by
  induction n with
  | zero => exact hz
  | succ n ih =>
    change F (total n f + f n) = _ + _
    rw [ha, ih]
    rfl

lemma step_map' [Neg B] [Neg C] (hn : ∀ x, F (-x) = -F x) (i : ℕ)
    (f : ℕ → B) (h : ℕ) :
    F (step i f h) = step i (fun d => F (f d)) h := by
  simp only [step, forceN_eq]
  split <;> simp only [hn, total_map F hz ha]

lemma run_map' [Neg B] [Neg C] (hn : ∀ x, F (-x) = -F x) (path : Word)
    (f : ℕ → B) (h : ℕ) :
    F (run f path h) = run (fun d => F (f d)) path h := by
  induction path generalizing h with
  | nil => rfl
  | cons i b ih =>
    change F (step i (run f b) h) = step i (run _ b) h
    rw [step_map' F hz ha hn]
    exact congrArg (fun f => step i f h) (funext ih)

end Generic

variable {M : Type} [AddCommGroup M]

def fold (f : ℕ → M) (x : Table) : M :=
  (x.map (fun a => a.2 • f a.1)).sum

def lin (f : ℕ → M) (t : Tape) : M :=
  tapeSum (fun h c => c • f h) t

@[simp] lemma fold_nil (f : ℕ → M) : fold f [] = 0 := rfl
@[simp] lemma fold_cons (f : ℕ → M) (a : Term) (x : Table) :
    fold f (a::x) = a.2 • f a.1 + fold f x := rfl

lemma fold_append (f : ℕ → M) (x y : Table) :
    fold f (x ++ y) = fold f x + fold f y := by
  simp [fold]

lemma fold_unpack (f : ℕ → M) (t : Tape) : fold f (unpack t) = lin f t := by
  have hf (x y : Raw) :
      fold f (x+y).terms = fold f x.terms + fold f y.terms :=
    fold_append f _ _
  rw [unpack, tape_map (fun x : Raw => fold f x.terms) rfl hf]
  simp [lin]

lemma lin_map {N : Type} [AddCommGroup N] (φ : M →+ N) (f : ℕ → M) (t : Tape) :
    φ (lin f t) = lin (fun h => φ (f h)) t := by
  rw [lin, tape_map φ (map_zero φ) (map_add φ)]
  simp only [lin, map_zsmul]

lemma merge_cons (a b : Term) (x y : Table) :
    merge (a::x) (b::y) =
      if a.1 < b.1 then a :: merge x (b::y)
      else if b.1 < a.1 then b :: merge (a::x) y
      else if a.2 + b.2 = 0 then merge x y
      else (a.1, a.2+b.2) :: merge x y := rfl

lemma fold_merge (f : ℕ → M) (x y : Table) :
    fold f (merge x y) = fold f x + fold f y := by
  induction x generalizing y with
  | nil => simp [merge]
  | cons a x hx =>
    induction y with
    | nil => rw [fold_nil, add_zero]; rfl
    | cons b y hy =>
      rw [merge_cons]
      split
      · rw [fold_cons, hx, fold_cons f a, add_assoc]
      split
      · rw [fold_cons, hy, fold_cons f b, add_left_comm]
      rename_i h h'
      have he : b.1 = a.1 := by omega
      rw [fold_cons f a, fold_cons f b, he, add_add_add_comm, ← add_smul]
      split
      · rename_i hz
        rw [hz, zero_smul, zero_add, hx]
      rw [fold_cons, hx]

def read (f : ℕ → M) (x : Sparse) : M := fold f x.terms

@[simp] lemma read_zero (f : ℕ → M) : read f 0 = 0 := rfl
lemma read_add (f : ℕ → M) (x y : Sparse) : read f (x+y) = read f x + read f y :=
  fold_merge f _ _

lemma read_neg (f : ℕ → M) (x : Sparse) : read f (-x) = - read f x := by
  change fold f (x.terms.map (fun a => (a.1,-a.2))) = -fold f x.terms
  induction x.terms with
  | nil => simp
  | cons a t ih => simp [ih, neg_add_rev, add_comm]

lemma read_scale (f : ℕ → M) (c : ℤ) (x : Sparse) : read f (scale c x) = c • read f x := by
  change fold f (x.terms.map (fun a => (a.1,c*a.2))) = c • fold f x.terms
  induction x.terms with
  | nil => simp
  | cons a t ih => simp [ih, mul_smul, smul_add]

@[simp] lemma read_single (f : ℕ → M) (c : ℤ) (h : ℕ) :
    read f (single c h) = c • f h := by simp [read, single]

lemma read_start (f : ℕ → M) (a b c : ℕ) (path : Word) :
    fold f (start a b c path) = assemble a b c path f := by
  change read f (triple scale a b c (run (single 1) path)) = _
  simp only [assemble, triple, slice, total_map (read f) (read_zero f) (read_add f),
    read_scale, run_map' (read f) (read_zero f) (read_add f) (read_neg f),
    read_single, one_smul, scaled]

lemma read_scaled_step (f : ℕ → M) (c : ℤ) (i h : ℕ) :
    read f (step i (single c) h) = c • step i f h := by
  rw [step_map' (read f) (read_zero f) (read_add f) (read_neg f)]
  simp only [step, forceN_eq, total_eq, read_single]
  split <;> simp [Finset.smul_sum]

def update (i : ℕ) (f : ℕ → M) (h : ℕ) : M :=
  step i f h - step i f (inc h i)

theorem fold_iterate (f : ℕ → M) (i : ℕ) (x : Tape) :
    fold f (iterate i x) = lin (update i f) x := by
  change read f (tapeSum (fun h c => forceN h (fun v => combine i v c)) x) = _
  rw [tape_map (read f) (read_zero f) (read_add f)]
  simp only [lin, update, combine, forceN_eq, read_add, read_scaled_step, smul_add, smul_neg,
    neg_smul, sub_eq_add_neg]

theorem verify_eq {i : ℕ} {x y : Tape} (ok : verify i x y = true) (f : ℕ → M) :
    lin (update i f) x = lin f y := by
  have ht : iterate i x = unpack y := eq_of_beq (Bool.and_eq_true_iff.mp ok).2
  rw [← fold_iterate, ht, fold_unpack]

theorem start_eq {a b c : ℕ} {path : Word} {t : Tape} (ok : (start a b c path == unpack t) = true)
    (f : ℕ → M) : assemble a b c path f = lin f t := by
  rw [← read_start, eq_of_beq ok, fold_unpack]

lemma sample_eq (t : Tape) (n m : ℕ) : lin (vandEval n m) t = sample t n m := by
  simp only [lin, sample, forceN_eq, zsmul_eq_mul, Int.cast_id]

end
end KeyLab.Sparse
