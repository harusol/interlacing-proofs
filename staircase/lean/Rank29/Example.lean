import Rank29.Words
import Rank29.LowerTrace
import Rank29.UpperTrace

/-!
At rank 29 the first seven positions and the last seventeen positions of
the complement are fixed. In one-based notation the left cover swaps the
values 19 and 20 at positions 8 and 10.
-/
namespace KeyLab.Example29
noncomputable section
open Sparse Kernel

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

def a : Word := [9,8,7,9,8,10,9,8]
def w := (perm a).trans (rev 29)
def u := left 18 w

theorem w_values : oneLine 29 w =
    [29,28,27,26,25,24,23,19,18,20,22,21,17,16,15,14,13,
     12,11,10,9,8,7,6,5,4,3,2,1] := by decide +kernel

theorem u_values : oneLine 29 u =
    [29,28,27,26,25,24,23,20,18,19,22,21,17,16,15,14,13,
     12,11,10,9,8,7,6,5,4,3,2,1] := by decide +kernel

theorem valid_a : Valid 29 a := by simp [Valid, a]
theorem reduced_a : Reduced a := by
  simp only [a, Reduced, Ascent]
  decide +kernel

theorem w_rank : InRank 29 w := by
  intro j hj
  rw [w, Equiv.trans_apply, valid_a.inRank j hj, rev_rank _ j hj]

theorem u_rank : InRank 29 u := w_rank.leftStep (by decide : 18+1 < 29)
theorem asc : Ascent 18 w := by unfold Ascent; decide +kernel
theorem cover : LeftCover 29 w u := ⟨w_rank,18,by decide,asc,rfl⟩

theorem w_length : invCount 29 w = 398 := by
  have h := rev_count valid_a.inRank
  rw [(reduced_iff valid_a).mp reduced_a] at h
  rw [show (29*29-29)/2 = 398 + a.length by decide +kernel] at h
  exact Nat.add_right_cancel h

theorem u_length : invCount 29 u = 399 := by rw [cover.count, w_length]

theorem w_down : Down w (longWord 7 ++ []) := by
  rw [List.append_nil, long_seven]
  simp only [Down]
  decide +kernel

theorem u_down : Down u (longWord 7 ++ [0]) := by
  rw [long_seven]
  simp only [List.cons_append, List.nil_append, Down]
  decide +kernel

theorem w_code : ∀ j, j < 29 →
    code 29 (follow w (longWord 7 ++ [])) j = raised (three 3 3 2) 7 j := by
  apply code_check
  decide +kernel

theorem u_code : ∀ j, j < 29 →
    code 29 (follow u (longWord 7 ++ [0])) j = raised (three 4 2 2) 7 j := by
  apply code_check
  decide +kernel

theorem w_expansion : dual 28 w_rank = lin (atom 29 28) Lower.b21.all :=
  reduce_to_trace w_rank (by decide : 3 < 16) (by decide : 3 ≤ 3) (by decide : 2 ≤ 3)
    (valid_nil 3) w_down w_code Lower.trace

theorem u_expansion : dual 28 u_rank = lin (atom 29 28) Upper.b21.all :=
  reduce_to_trace u_rank (by decide : 4 < 16) (by decide : 2 ≤ 4) (by decide : 2 ≤ 2)
    (by simp [Valid] : Valid 3 [0]) u_down u_code Upper.trace

end
end KeyLab.Example29
