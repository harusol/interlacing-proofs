import Infinite.LowerBounda
import Infinite.LowerBoundb
import Infinite.LowerBoundc
import Infinite.LowerBoundd
import Infinite.LowerLeading
import Infinite.LowerJoin1
import Infinite.LowerJoin2
import Infinite.UpperBounda
import Infinite.UpperBoundb
import Infinite.UpperBoundc
import Infinite.UpperBoundd
import Infinite.UpperLeading
import Infinite.UpperJoin1
import Infinite.UpperJoin2
import Infinite.Numbers

/-! Initial certificates for the two sparse supports. -/
namespace KeyLab.Unbounded
noncomputable section
open Kernel Sparse

theorem valid_join {x y : Tape} (hx : valid x = true) (hy : valid y = true) :
    valid (.join x y) = true := by
  rw [valid,show unpack (.join x y) = unpack x ++ unpack y by rfl,List.all_append]
  change (valid x && valid y) = true
  rw [hx,hy]; rfl


theorem third_join (x y : Tape) : third (.join x y) = third x + third y := rfl

theorem Lower.support : valid Sparse.Lower.b21.all = true :=
  valid_join (valid_join Lower.supporta Lower.supportb) (valid_join Lower.supportc Lower.supportd)

theorem Lower.third : (Unbounded.third Sparse.Lower.b21.all : Int) ≤
    256 * fastVand 29 3 leader := by
  rw [Bundle.all,third_join,third_join,third_join,
    Lower.bounda,Lower.boundb,Lower.boundc,Lower.boundd]
  decide +kernel

theorem Upper.support : valid Sparse.Upper.b21.all = true :=
  valid_join (valid_join Upper.supporta Upper.supportb) (valid_join Upper.supportc Upper.supportd)

theorem Upper.third : (Unbounded.third Sparse.Upper.b21.all : Int) ≤
    256 * fastVand 29 3 leader := by
  rw [Bundle.all,third_join,third_join,third_join,
    Upper.bounda,Upper.boundb,Upper.boundc,Upper.boundd]
  decide +kernel

end
end KeyLab.Unbounded
