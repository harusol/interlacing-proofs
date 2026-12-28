import CombineParts

namespace Combine
open Polynomial LaceMinor
noncomputable section

/-- Carrier uniformity need not be postulated separately. Triangularity and
binomial totals specify a candidate table. Uniform restriction counts and a
partition on every subface force the actual parts to have these counts. -/
theorem uniform_parts {α β : Type} (base : List α) (new parts : List α → List (List β))
    (A : Counts) (F : ℕ → List ℤ) (n : ℕ) (size : base.length ≤ n)
    (ht : Tri A n) (hf : Totals A F n)
    (count : ∀ s : List α, s.Sublist base → ∀ i ≤ s.length,
      (F s.length)[i]?.getD 0 = vector (new s) i)
    (part : ∀ s : List α, s.Sublist base → (new s).Perm (s.sublists.flatMap parts))
    (small : ∀ s : List α, s.Sublist base → ∀ f ∈ parts s, f.length ≤ s.length)
    (s : List α) (hs : s.Sublist base) (i : ℕ) (hi : i ≤ n) :
    vector (parts s) i = A s.length i := by
  induction h : s.length using Nat.strong_induction_on generalizing s i with
  | h m ih =>
    have hm : m ≤ n := h ▸ hs.length_le.trans size
    by_cases le : i ≤ m
    · let B : Counts := fun k => if k = m then vector (parts s) else A k
      have hu : ∀ a ∈ s.sublists, ∀ j ≤ m, vector (parts a) j = B a.length j := by
        intro a ha j hj
        have sub := List.mem_sublists.mp ha
        by_cases he : a.length = m
        · have e := sub.eq_of_length (he.trans h.symm)
          simp [B, e, h]
        · have lt : a.length < m := lt_of_le_of_ne (sub.length_le.trans h.le) he
          rw [ih _ lt a (sub.trans hs) j (hj.trans hm) rfl]
          simp [B, he]
      have hsmall : ∀ a ∈ s.sublists, a.length ≤ m := fun a ha =>
        (List.mem_sublists.mp ha).length_le.trans h.le
      have e := count_parts B m s.sublists parts hsmall hu i le
      have eq : vector (new s) i = vector (s.sublists.flatMap parts) i :=
        congrArg Int.ofNat (List.Perm.countP_eq _ (part s hs))
      have c := count s hs i (le.trans h.ge)
      rw [eq, e, h, hf m hm i le, refineF] at c
      simp only [simplex_vector, h, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one,
        one_mul] at c
      have u : (∑ k ∈ Finset.range m, (m.choose k : ℤ) * B k i) =
          ∑ k ∈ Finset.range m, (m.choose k : ℤ) * A k i := by
        apply Finset.sum_congr rfl
        intro k hk
        simp [B, (Finset.mem_range.mp hk).ne]
      rw [u] at c
      simpa [B] using (add_left_cancel c).symm
    · rw [ht _ hi _ (by omega)]
      unfold vector
      have hzero : (parts s).countP (fun f => f.length == i) = 0 := by
        apply List.countP_eq_zero.mpr
        intro f hmem e
        have := small s hs f hmem
        rw [eq_of_beq e] at this
        omega
      rw [hzero, Nat.cast_zero]

#print axioms uniform_parts
end
end Combine
