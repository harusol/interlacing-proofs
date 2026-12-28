import KeyLab.Degree

/-!
Appending fixed points on the right preserves the staircase specialization
and hence its exact numerator. The same natural-number permutations are
used at both ranks. The added positions are all fixed, by InRank.
-/
namespace KeyLab
noncomputable section
open Polynomial

theorem InRank.weaken {m n : ℕ} {w : Perm} (hw : InRank m w) (h : m ≤ n) :
    InRank n w := fun j hj => hw j (h.trans hj)

theorem LeftCover.weaken {m n : ℕ} {w u : Perm} (hw : LeftCover m w u) (h : m ≤ n) :
    LeftCover n w u := by
  rcases hw with ⟨hr,i,hi,ha,rfl⟩
  exact ⟨hr.weaken h,i,hi.trans_le h,ha,rfl⟩

lemma P_empty (n k : ℕ) : P n [] k = 1 := by
  simp [P, key, act, seed, atOne]

theorem P_append_fixed {m n : ℕ} {a : Word} (ha : Valid m a) (h : m ≤ n) (k : ℕ) :
    P n a k = P m a k := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
  simpa only [block, List.map_nil, List.append_nil, P_empty, mul_one] using P_block ha r [] k

theorem specPoly_append_fixed {m n : ℕ} {w : Perm} (hw : InRank m w) (h : m ≤ n) :
    specPoly (hw.weaken h) = specPoly hw := by
  apply eq_of_infinite_eval_eq
  have hi : Function.Injective (fun k : ℕ => (k : ℝ)) := Nat.cast_injective
  apply (Set.infinite_range_of_injective hi).mono
  rintro x ⟨k,rfl⟩
  simp only [Set.mem_setOf, specPoly_eval (hw.weaken h) (expression_reduced hw) (expression_perm hw),
    specPoly_eval hw (expression_reduced hw) (expression_perm hw),
    P_append_fixed (expression_valid hw) h]

theorem keyH_append_fixed {m n : ℕ} {w : Perm} (hw : InRank m w) (h : m ≤ n) :
    keyH (hw.weaken h) = keyH hw :=
  congrArg H (specPoly_append_fixed hw h)

theorem invCount_append_fixed {m n : ℕ} {w : Perm} (hw : InRank m w) (h : m ≤ n) :
    invCount n w = invCount m w := by
  rw [← specPoly_degree (hw.weaken h), ← specPoly_degree hw, specPoly_append_fixed hw h]

/-- A left cover whose degrees differ by one and whose real roots do not
interlace. The degree parameter is the inversion count of the lower member. -/
def CounterAt (n d : ℕ) : Prop :=
  ∃ (w u : Perm) (hw : InRank n w) (hu : InRank n u),
    LeftCover n w u ∧ invCount n w = d ∧ invCount n u = d+1 ∧
    (keyH hw).natDegree + 1 = d ∧ (keyH hu).natDegree = d ∧
    ¬ InterlacesUp (keyH hw) (keyH hu)

theorem CounterAt.weaken {m n d : ℕ} (witness : CounterAt m d) (h : m ≤ n) :
    CounterAt n d := by
  obtain ⟨w,u,hw,hu,hc,h₁,h₂,h₃,h₄,h₅⟩ := witness
  refine ⟨w,u,hw.weaken h,hu.weaken h,hc.weaken h,?_⟩
  rw [invCount_append_fixed hw h, invCount_append_fixed hu h,
    keyH_append_fixed hw h, keyH_append_fixed hu h]
  exact ⟨h₁,h₂,h₃,h₄,h₅⟩

end
end KeyLab
