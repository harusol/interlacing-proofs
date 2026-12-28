import FiniteKey.Definitions

/-!
The only deviation from the required order is a swap at the left end.
Indices here increase from the most negative root to the least negative.
The obstruction uses the finite formulation of interlacing directly.
-/
namespace Staircase
noncomputable section
open Polynomial

variable {d n : ℕ} {f g : ℝ[X]}

/-- One-based values in order of positions. -/
def row (w : Sym n) : List ℕ :=
  List.ofFn fun i : Fin n => (w i).val + 1

/-- Starting at zero, the smaller polynomial takes slot 0 and then
the odd slots 3, 5, 7, ... . -/
def LowerSlot (i : ℕ) : Prop := i = 0 ∨ (3 ≤ i ∧ i%2 = 1)

/-- A strictly increasing list of all the roots of the two polynomials.
The higher-degree polynomial takes precisely the complementary slots. -/
def OneReversal (d : ℕ) (f g : ℝ[X]) : Prop :=
  0 < d ∧ f.natDegree = d ∧ g.natDegree = d+1 ∧
    ∃ r : Fin (2*d+1) → ℝ, StrictMono r ∧ (∀ i, r i < 0) ∧
      (∀ x, x ∈ f.roots ↔ ∃ i, LowerSlot i.val ∧ r i = x) ∧
      (∀ x, x ∈ g.roots ↔ ∃ i, ¬ LowerSlot i.val ∧ r i = x)

/-- Only the first two slots differ from alternating odd and even slots. -/
theorem lowerSlot_deviation (i : ℕ) :
    (¬ (LowerSlot i ↔ i%2 = 1)) ↔ i = 0 ∨ i = 1 := by
  unfold LowerSlot
  omega

/-- The two leftmost roots belong to f and g in that order. -/
theorem OneReversal.leftmost (h : OneReversal d f g) :
    ∃ a ∈ f.roots, ∃ b ∈ g.roots, a < b ∧
      (∀ x ∈ f.roots, x ≠ a → b < x) ∧ (∀ y ∈ g.roots, b ≤ y) := by
  obtain ⟨hd,_,_,r,hr,_,hf,hg⟩ := h
  let u : Fin (2*d+1) := ⟨0,by omega⟩
  let v : Fin (2*d+1) := ⟨1,by omega⟩
  have hu : LowerSlot u.val := Or.inl rfl
  have hv : ¬ LowerSlot v.val := by change ¬ LowerSlot 1; unfold LowerSlot; decide
  refine ⟨r u,(hf _).mpr ⟨u,hu,rfl⟩,r v,(hg _).mpr ⟨v,hv,rfl⟩,
    hr (show u < v from Nat.zero_lt_one),?_,?_⟩
  · intro x hx hx'
    obtain ⟨i,hi,rfl⟩ := (hf _).mp hx
    have h₀ : i.val ≠ 0 := fun he => hx' (congrArg r (Fin.ext he))
    apply hr
    change 1 < i.val
    unfold LowerSlot at hi
    omega
  intro y hy
  obtain ⟨i,hi,rfl⟩ := (hg _).mp hy
  apply hr.monotone
  change 1 ≤ i.val
  unfold LowerSlot at hi
  omega

/-- Every lower-degree root has a weakly smaller higher-degree root.
This argument uses the actual multiset enumerations in the definition. -/
theorem Interlaces.left_neighbor (h : Interlaces f g)
    (hd : g.natDegree = f.natDegree+1) (x : ℝ) (hx : x ∈ f.roots) :
    ∃ y ∈ g.roots, y ≤ x := by
  rcases h with ⟨_,a,b,ha,hb,hs⟩ | ⟨he,_⟩
  · unfold ListsRoots at ha hb
    rw [ha] at hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp (show x ∈ List.ofFn a from hx)
    refine ⟨b i.castSucc,?_,(hs i).1⟩
    rw [hb]
    exact List.mem_ofFn.mpr ⟨i.castSucc,rfl⟩
  omega

theorem OneReversal.not_interlaces (h : OneReversal d f g) : ¬ Interlaces f g := by
  intro he
  obtain ⟨a,ha,b,_,hab,_,hb⟩ := h.leftmost
  obtain ⟨x,hx,hxa⟩ := he.left_neighbor (by rw [h.2.1,h.2.2.1]) a ha
  exact hab.not_ge ((hb x hx).trans hxa)

end
end Staircase
