import CombineUniform

namespace Combine
open Polynomial LaceMinor
noncomputable section

/-- Recover a carrier table from total restriction counts alone. -/
def recover (F : ℕ → List ℤ) (m i : ℕ) : ℤ :=
  if i ≤ m then (F m)[i]?.getD 0 -
    ∑ k ∈ Finset.range m, (m.choose k : ℤ) * (if _h : k < m then recover F k i else 0)
  else 0
termination_by m

theorem recover_tri (F : ℕ → List ℤ) (n : ℕ) : Tri (recover F) n := by
  intro i _ s hs
  rw [recover, if_neg (Nat.not_le.mpr hs)]

theorem recover_totals (F : ℕ → List ℤ) (n : ℕ) : Totals (recover F) F n := by
  intro m _ i hi
  rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul,
    recover, if_pos hi, add_comm, sub_add_eq_add_sub]
  have e : (∑ k ∈ Finset.range m, (m.choose k : ℤ) * (if _h : k < m then recover F k i else 0)) =
      ∑ k ∈ Finset.range m, (m.choose k : ℤ) * recover F k i := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [dif_pos (Finset.mem_range.mp hk)]
  rw [e, add_sub_cancel_right]

theorem from_restrictions {α β : Type} (base : List α) (new parts : List α → List (List β))
    (F : ℕ → List ℤ)
    (count : ∀ s : List α, s.Sublist base → ∀ i ≤ s.length,
      (F s.length)[i]?.getD 0 = vector (new s) i)
    (part : ∀ s : List α, s.Sublist base → (new s).Perm (s.sublists.flatMap parts))
    (small : ∀ s : List α, s.Sublist base → ∀ f ∈ parts s, f.length ≤ s.length)
    (s : List α) (hs : s.Sublist base) (i : ℕ) :
    vector (parts s) i = recover F s.length i :=
  uniform_parts base new parts (recover F) F (base.length+i) (by omega)
    (recover_tri _ _) (recover_totals _ _) count part small s hs i (by omega)

theorem canonical_law {α β : Type} (base : List α) (new parts : List α → List (List β))
    (F : ℕ → List ℤ)
    (count : ∀ s : List α, s.Sublist base → ∀ i ≤ s.length,
      (F s.length)[i]?.getD 0 = vector (new s) i)
    (part : ∀ s : List α, s.Sublist base → (new s).Perm (s.sublists.flatMap parts))
    (small : ∀ s : List α, s.Sublist base → ∀ f ∈ parts s, f.length ≤ s.length)
    (s : List α) (hs : s.Sublist base) :
    sumH s.length (vector (new s)) = transform (recover F) s.length (sumH s.length (vector s.sublists)) :=
  subdivision _ _ _ _ parts (fun _ h => (List.mem_sublists.mp h).length_le) (part s hs)
    (fun a ha i _ => from_restrictions base new parts F count part small a
      ((List.mem_sublists.mp ha).trans hs) i)

#print axioms recover_totals
#print axioms canonical_law
end
end Combine
