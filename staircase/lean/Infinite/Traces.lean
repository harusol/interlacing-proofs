import Rank29.Example

/-!
Repeat the same 21 elementary sparsity checks at arbitrary rank. The
exponent bound used to clear Laurent denominators is now the rank itself.
-/
namespace KeyLab.Sparse
noncomputable section
open Kernel

namespace Lower

theorem trace_uniform {n : ℕ} (hn : 29 ≤ n) :
    Tact [6,7,8,5,6,7,4,5,6,3,4,5,2,3,4,1,2,3,0,1,2]
      (assemble 3 3 2 [] (atom n n)) = lin (atom n n) b21.all := by
  have hp : 15 ≤ n := by omega
  have h0 := (Tact_nil _).trans (start_eq initial (atom n n))
  have h1 := extend h0 (verify_step (by omega : 2+1 < n) hp pass1)
  have h2 := extend h1 (verify_step (by omega : 1+1 < n) hp pass2)
  have h3 := extend h2 (verify_step (by omega : 0+1 < n) hp pass3)
  have h4 := extend h3 (verify_step (by omega : 3+1 < n) hp pass4)
  have h5 := extend h4 (verify_step (by omega : 2+1 < n) hp pass5)
  have aux := extend h5 (verify_step (by omega : 1+1 < n) hp pass6)
  have h6 := aux.trans (reordered _ regroup)
  have h7 := extend h6 (check4_step (by omega : 4+1 < n) hp pass7)
  have h8 := extend h7 (check4_step (by omega : 3+1 < n) hp pass8)
  have h9 := extend h8 (check4_step (by omega : 2+1 < n) hp pass9)
  have h10 := extend h9 (check4_step (by omega : 5+1 < n) hp pass10)
  have h11 := extend h10 (check4_step (by omega : 4+1 < n) hp pass11)
  have h12 := extend h11 (check4_step (by omega : 3+1 < n) hp pass12)
  have h13 := extend h12 (check4_step (by omega : 6+1 < n) hp pass13)
  have h14 := extend h13 (check4_step (by omega : 5+1 < n) hp pass14)
  have h15 := extend h14 (check4_step (by omega : 4+1 < n) hp pass15)
  have h16 := extend h15 (check4_step (by omega : 7+1 < n) hp pass16)
  have h17 := extend h16 (check4_step (by omega : 6+1 < n) hp pass17)
  have h18 := extend h17 (check4_step (by omega : 5+1 < n) hp pass18)
  have h19 := extend h18 (check4_step (by omega : 8+1 < n) hp pass19)
  have h20 := extend h19 (check4_step (by omega : 7+1 < n) hp pass20)
  have h21 := extend h20 (check4_step (by omega : 6+1 < n) hp pass21)
  exact h21

end Lower

namespace Upper

theorem trace_uniform {n : ℕ} (hn : 29 ≤ n) :
    Tact [6,7,8,5,6,7,4,5,6,3,4,5,2,3,4,1,2,3,0,1,2]
      (assemble 4 2 2 [0] (atom n n)) = lin (atom n n) b21.all := by
  have hp : 15 ≤ n := by omega
  have h0 := (Tact_nil _).trans (start_eq initial (atom n n))
  have h1 := extend h0 (verify_step (by omega : 2+1 < n) hp pass1)
  have h2 := extend h1 (verify_step (by omega : 1+1 < n) hp pass2)
  have h3 := extend h2 (verify_step (by omega : 0+1 < n) hp pass3)
  have h4 := extend h3 (verify_step (by omega : 3+1 < n) hp pass4)
  have h5 := extend h4 (verify_step (by omega : 2+1 < n) hp pass5)
  have aux := extend h5 (verify_step (by omega : 1+1 < n) hp pass6)
  have h6 := aux.trans (reordered _ regroup)
  have h7 := extend h6 (check4_step (by omega : 4+1 < n) hp pass7)
  have h8 := extend h7 (check4_step (by omega : 3+1 < n) hp pass8)
  have h9 := extend h8 (check4_step (by omega : 2+1 < n) hp pass9)
  have h10 := extend h9 (check4_step (by omega : 5+1 < n) hp pass10)
  have h11 := extend h10 (check4_step (by omega : 4+1 < n) hp pass11)
  have h12 := extend h11 (check4_step (by omega : 3+1 < n) hp pass12)
  have h13 := extend h12 (check4_step (by omega : 6+1 < n) hp pass13)
  have h14 := extend h13 (check4_step (by omega : 5+1 < n) hp pass14)
  have h15 := extend h14 (check4_step (by omega : 4+1 < n) hp pass15)
  have h16 := extend h15 (check4_step (by omega : 7+1 < n) hp pass16)
  have h17 := extend h16 (check4_step (by omega : 6+1 < n) hp pass17)
  have h18 := extend h17 (check4_step (by omega : 5+1 < n) hp pass18)
  have h19 := extend h18 (check4_step (by omega : 8+1 < n) hp pass19)
  have h20 := extend h19 (check4_step (by omega : 7+1 < n) hp pass20)
  have h21 := extend h20 (check4_step (by omega : 6+1 < n) hp pass21)
  exact h21

end Upper

end
end KeyLab.Sparse
