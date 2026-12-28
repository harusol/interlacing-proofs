import KeyLab.Example34
import KeyLab.Dual

/-!
Concrete short forms of the two dual polynomials in rank 34.
The code checks and right descents are evaluated by Lean's kernel.
-/
namespace KeyLab
open Finset

/-- List version for a kernel computation; its correctness is proved by induction. -/
def codeEval (n : ℕ) (w : Perm) (i : ℕ) :=
  ((List.range n).map (fun j => if i < j ∧ w i < w j then (1:ℕ) else 0)).sum

theorem codeEval_eq (n : ℕ) (w : Perm) (i : ℕ) : codeEval n w i = code n w i := by
  induction n with
  | zero => simp [codeEval, code, later]
  | succ n ih =>
    unfold codeEval code later at *
    rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]
    simp

theorem code_check {n : ℕ} {w : Perm} {c : ℕ → ℕ}
    (h : (List.range n).map (codeEval n w) = (List.range n).map c) :
    ∀ i, i < n → code n w i = c i := by
  intro i hi
  rw [← codeEval_eq]
  exact List.map_inj_left.mp h i (List.mem_range.mpr hi)

def three (a b c : ℕ) : ℕ → ℕ
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => 0

theorem three_down {a b c : ℕ} (ha : b ≤ a) (hb : c ≤ b) (i : ℕ) :
    three a b c (i+1) ≤ three a b c i := by
  match i with
  | 0 => exact ha
  | 1 => exact hb
  | _+2 => exact Nat.zero_le _

theorem dual_checked {n p : ℕ} {w : Perm} {b : Word} {c : ℕ → ℕ} (hw : InRank n w)
    (hp : n-1 ≤ p) (h : Down w b) (hc : ∀ j, j < n → code n (follow w b) j = c j)
    (hd : ∀ i, c (i+1) ≤ c i) :
    dual p hw = act b (shape n p c) := by
  have hh : Dominant n (follow w b) := by
    intro i hi
    rw [hc _ hi, hc _ (by omega : i < n)]
    exact hd i
  rw [dual_short hw hp h hh]
  congr 1
  exact prod_congr rfl (fun j hj => by rw [hc _ (mem_range.mp hj)])

namespace Example34

def pathW : Word := [3,4,5,2,3,4,1,2,3,0,1,2]
def pathU : Word := 4::pathW

theorem u_rank : InRank 34 u := w_rank.leftStep (by decide : 26+1 < 34)

theorem w_down : Down w pathW := by
  simp only [pathW, Down]
  decide +kernel

theorem u_down : Down u pathU := by
  simp only [pathU, pathW, Down]
  decide +kernel

theorem w_code : ∀ i, i < 34 → code 34 (follow w pathW) i = three 7 7 6 i := by
  apply code_check
  decide +kernel

theorem u_code : ∀ i, i < 34 → code 34 (follow u pathU) i = three 8 6 6 i := by
  apply code_check
  decide +kernel

theorem w_dual : dual 33 w_rank = act pathW (shape 34 33 (three 7 7 6)) :=
  dual_checked w_rank (by decide) w_down w_code (three_down (by decide) (by decide))

theorem u_dual : dual 33 u_rank = act pathU (shape 34 33 (three 8 6 6)) :=
  dual_checked u_rank (by decide) u_down u_code (three_down (by decide) (by decide))

end Example34
end KeyLab
