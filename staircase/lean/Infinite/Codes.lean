import Infinite.Family

/-! Extending the descending tail preserves the short sequence of right descents
and its complementary code, with zero entries at the new positions. -/
namespace KeyLab.Unbounded
noncomputable section
open Kernel Sparse Finset

lemma right_lift (i n : ℕ) (z : Perm) : right i (lift29 n z) = lift29 n (right i z) := rfl

lemma follow_lift (n : ℕ) (z : Perm) (b : Word) :
    follow (lift29 n z) b = lift29 n (follow z b) := by
  induction b generalizing z with
  | nil => rfl
  | cons i b ih => rw [follow,follow,right_lift,ih]

lemma lift_down {n : ℕ} (hn : 29 ≤ n) {z : Perm} (hz : InRank 29 z)
    {b : Word} (hd : Down z b) : Down (lift29 n z) b := by
  induction b generalizing z with
  | nil => trivial
  | cons i b ih =>
    rw [Down] at hd ⊢
    have hi := Descent.bound (w := z.symm) (i := i) hd.1 hz.inv
    rw [lift_first hn hz hi,lift_first hn hz (by omega),right_lift]
    exact ⟨Nat.add_lt_add_left hd.1 _, ih (hz.rightStep hi) hd.2⟩

lemma lift_code {n i : ℕ} (hn : 29 ≤ n) {z : Perm} (hz : InRank 29 z) (hi : i < n) :
    code n (lift29 n z) i = code 29 z i := by
  rw [code,code,later,later]
  calc
    _ = ∑ j ∈ range 29, if i < j ∧ lift29 n z i < lift29 n z j then 1 else 0 := by
      symm
      refine sum_subset (range_mono hn) ?_
      intro j hj h
      rw [mem_range] at hj h
      rw [if_neg]
      intro hh
      have he := hh.2
      rw [lift_last hz (by omega) hj] at he
      by_cases k : i < 29
      · rw [lift_first hn hz k] at he
        omega
      rw [lift_last hz (by omega) hi] at he
      omega
    _ = _ := by
      refine sum_congr rfl fun j hj => ?_
      have hj := mem_range.mp hj
      by_cases k : i < j
      · rw [lift_first hn hz hj,lift_first hn hz (k.trans hj)]
        simp
      simp [k]

lemma raised_zero (a b c : ℕ) {i : ℕ} (hi : 29 ≤ i) :
    raised (three a b c) 7 i = 0 := by
  have he : ∀ k, k+3 ≤ i → raised (three a b c) k i = 0 := by
    intro k
    induction k with
    | zero =>
      intro h
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ i by omega)
      rw [Nat.add_comm 3 j]
      rfl
    | succ k ih =>
      intro h
      rw [raised,grow,ih (by omega),if_neg (by omega),Nat.zero_add]
  exact he 7 (by omega)

lemma lift_checked {n : ℕ} (hn : 29 ≤ n) {z : Perm} (hz : InRank 29 z)
    {b : Word} (hd : Down z b) {x y w : ℕ}
    (hc : ∀ j, j < 29 → code 29 (follow z b) j = raised (three x y w) 7 j) :
    ∀ j, j < n → code n (follow (lift29 n z) b) j = raised (three x y w) 7 j := by
  intro i hi
  rw [follow_lift,lift_code hn (hd.rank hz) hi]
  by_cases he : i < 29
  · exact hc i he
  rw [raised_zero x y w (by omega),code]
  have h := later_bound 29 (follow z b) i (follow z b i)
  omega

end
end KeyLab.Unbounded
