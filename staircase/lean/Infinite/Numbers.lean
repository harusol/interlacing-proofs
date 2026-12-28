import Infinite.LowerSum1
import Infinite.LowerSum2
import Infinite.UpperSum1
import Infinite.UpperSum2
import Infinite.Basic

/-! Exact integer inequalities for 29 ≤ n < 100, and initial tail bounds. -/
namespace KeyLab.Unbounded
noncomputable section
open Sparse Kernel

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem finite_tests :
    checkRange Lower.sums1 Lower.sums2 Upper.sums1 Upper.sums2 = true := by
  decide +kernel

theorem abs_start :
    value Lower.sums1 0 ≤ 2 * front 29 1 leader ∧
    value Upper.sums1 0 ≤ 2 * front 29 1 leader := by
  decide +kernel

theorem residual_start :
    10 * value Lower.sums1 72 ≤ front 100 1 runner ∧
    10 * value Upper.sums1 72 ≤ front 100 1 runner ∧
    10 * value Lower.sums2 72 ≤ front 100 2 runner ∧
    10 * value Upper.sums2 72 ≤ front 100 2 runner := by
  decide +kernel

theorem ratio_start :
    0 < front 100 1 runner ∧ front 100 1 runner ≤ front 100 1 leader ∧
    0 < front 100 2 runner ∧ front 100 2 runner ≤ front 100 2 leader ∧
    2 * front 100 1 runner * front 100 2 leader ≤ front 100 2 runner * front 100 1 leader ∧
    16 * front 100 1 leader < 2^100 * front 100 1 runner := by
  decide +kernel

theorem growth_start :
    0 < fastVand 29 1 leader ∧ fastVand 29 1 leader ≤ fastVand 29 3 leader ∧
    (2 : Int)^(2*29+24) * fastVand 29 1 leader * fastVand 29 3 leader ≤
      (fastVand 29 2 leader)^2 := by
  decide +kernel

end
end KeyLab.Unbounded
