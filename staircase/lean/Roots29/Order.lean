import Roots29.Intervals

/-!
A joint certificate for all 795 real roots. Every index is zero-based and
the sequence runs from the root closest to zero towards the left. The
predicted alternating order has the lower polynomial in the odd slots.
-/
namespace KeyLab.Full
noncomputable section
open Polynomial

set_option maxRecDepth 4096
set_option maxHeartbeats 800000

def lowIndices := (List.range 795).filter lowerSlot
def highIndices := (List.range 795).filter (fun i => ! lowerSlot i)

theorem low_count : lowIndices.length = 397 := by decide +kernel
theorem high_count : highIndices.length = 398 := by decide +kernel

/-- The last two slots, and only those slots, differ from alternation. -/
theorem deviations :
    (List.range 795).filter (fun i => lowerSlot i != (i%2 == 1)) = [793,794] := by
  decide +kernel

lemma low_mem (i : ℕ) : i ∈ lowIndices ↔ i < 795 ∧ lowerSlot i = true := by
  simp [lowIndices]
lemma high_mem (i : ℕ) : i ∈ highIndices ↔ i < 795 ∧ lowerSlot i = false := by
  simp [highIndices]

def SimpleNegative (p : ℝ[X]) : Prop :=
  p.Splits ∧ p.roots.Nodup ∧ ∀ x ∈ p.roots, x < 0

def OuterReversal (f g : ℝ[X]) : Prop :=
  ∃ r : ℕ → ℝ, (∀ i, i < 795 → r i < 0) ∧
    (∀ i j, i < j → j < 795 → r j < r i) ∧
    f.roots = ((lowIndices.map r : List ℝ) : Multiset ℝ) ∧
    g.roots = ((highIndices.map r : List ℝ) : Multiset ℝ)

def Joint (f g : ℝ[X]) : Prop :=
  f.natDegree = 397 ∧ g.natDegree = 398 ∧ SimpleNegative f ∧ SimpleNegative g ∧
    (∀ x ∈ f.roots, x ∉ g.roots) ∧ OuterReversal f g

lemma indices_distinct {r : ℕ → ℝ} (hd : ∀ i j, i < j → j < 795 → r j < r i)
    {i j : ℕ} (hi : i < 795) (hj : j < 795) (he : r i = r j) : i = j := by
  rcases lt_trichotomy i j with h|h|h
  · exact ((hd i j h hj).ne he.symm).elim
  · exact h
  exact ((hd j i h hi).ne he).elim

lemma root_cover {p : ℝ[X]} {r : ℕ → ℝ} {l : List ℕ} (hd : 0 < p.natDegree)
    (hl : l.length = p.natDegree) (hn : l.Nodup) (hi : ∀ i ∈ l, i < 795)
    (hr : ∀ i ∈ l, p.eval (r i) = 0) (hs : ∀ i, i < 795 → r i < 0)
    (hm : ∀ i j, i < j → j < 795 → r j < r i) :
    SimpleNegative p ∧ p.roots = ((l.map r : List ℝ) : Multiset ℝ) := by
  have hne : p ≠ 0 := ne_zero_of_natDegree_gt hd
  have hnodup : ((l.map r : List ℝ) : Multiset ℝ).Nodup := by
    exact List.Nodup.map_on (fun i h j k e => indices_distinct hm (hi i h) (hi j k) e) hn
  have hle : ((l.map r : List ℝ) : Multiset ℝ) ≤ p.roots := by
    apply (Multiset.le_iff_subset hnodup).mpr
    intro x hx
    obtain ⟨i,hj,rfl⟩ := List.mem_map.mp (show x ∈ l.map r from hx)
    exact (mem_roots hne).mpr (hr i hj)
  have heq : p.roots = ((l.map r : List ℝ) : Multiset ℝ) := by
    symm
    apply Multiset.eq_of_le_of_card_le hle
    simpa only [Multiset.coe_card,List.length_map,hl] using card_roots' p
  refine ⟨⟨splits_iff_card_roots.mpr ?_,heq.symm ▸ hnodup,?_⟩,heq⟩
  · simp [heq,hl]
  intro x hx
  rw [heq] at hx
  obtain ⟨i,hj,rfl⟩ := List.mem_map.mp (show x ∈ l.map r from hx)
  exact hs i (hi i hj)

theorem joint_of_roots {f g : ℝ[X]} (hf : f.natDegree = 397) (hg : g.natDegree = 398)
    (r : ℕ → ℝ) (hs : ∀ i, i < 795 → r i < 0)
    (hm : ∀ i j, i < j → j < 795 → r j < r i)
    (he : ∀ i, i < 795 → (if lowerSlot i then f else g).eval (r i) = 0) : Joint f g := by
  have h₁ : ∀ i ∈ lowIndices, f.eval (r i) = 0 := by
    intro i hi
    obtain ⟨hl,hb⟩ := (low_mem _).mp hi
    simpa only [hb,if_true] using he i hl
  have h₂ : ∀ i ∈ highIndices, g.eval (r i) = 0 := by
    intro i hi
    obtain ⟨hl,hb⟩ := (high_mem _).mp hi
    simpa [hb] using he i hl
  obtain ⟨fs,fr⟩ := root_cover (p := f) (by omega) (low_count.trans hf.symm)
    (List.nodup_range.filter _) (fun i h => ((low_mem i).mp h).1) h₁ hs hm
  obtain ⟨gs,gr⟩ := root_cover (p := g) (by omega) (high_count.trans hg.symm)
    (List.nodup_range.filter _) (fun i h => ((high_mem i).mp h).1) h₂ hs hm
  refine ⟨hf,hg,fs,gs,?_,r,hs,hm,fr,gr⟩
  intro x hx hy
  rw [fr] at hx
  rw [gr] at hy
  obtain ⟨i,hi,ei⟩ := List.mem_map.mp (show x ∈ lowIndices.map r from hx)
  obtain ⟨j,hj,ej⟩ := List.mem_map.mp (show x ∈ highIndices.map r from hy)
  obtain ⟨hi',h₁'⟩ := (low_mem i).mp hi
  obtain ⟨hj',h₂'⟩ := (high_mem j).mp hj
  have hij := indices_distinct hm hi' hj' (ei.trans ej.symm)
  rw [hij,h₂'] at h₁'
  contradiction

def cut (grid : List Point) (i : ℕ) := location (item grid i (0,0))

theorem joint_from_tests {f g : Coefs} {grid : List Point} (hf : (poly f).natDegree = 397)
    (hg : (poly g).natDegree = 398) (hf' : Positive f) (hg' : Positive g)
    (ht : Passes (testPair f g grid) 795) : Joint (poly f) (poly g) := by
  have exists_root (i : ℕ) (hi : i < 795) :
      ∃ z : ℝ, cut grid (i+1) < z ∧ z < cut grid i ∧
        (if lowerSlot i then poly f else poly g).eval z = 0 := by
    have H := ht i hi
    rw [testPair] at H
    split at H
    · rename_i h
      rw [if_pos h]
      exact interval_root hf' H
    rename_i h
    rw [if_neg h]
    exact interval_root hg' H
  let r (i : ℕ) : ℝ := if h : i < 795 then (exists_root i h).choose else 0
  have hr (i : ℕ) (hi : i < 795) :
      cut grid (i+1) < r i ∧ r i < cut grid i ∧
        (if lowerSlot i then poly f else poly g).eval (r i) = 0 := by
    simp only [r,dif_pos hi]
    exact (exists_root i hi).choose_spec
  apply joint_of_roots hf hg r _ _ (fun i hi => (hr i hi).2.2)
  · exact fun i hi => (hr i hi).2.1.trans_le (location_nonpos _)
  intro i j hij hj
  induction j with
  | zero => omega
  | succ j ih =>
    have hstep : r (j+1) < r j := (hr (j+1) hj).2.1.trans (hr j (by omega)).1
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hij) with rfl|h
    · exact hstep
    exact hstep.trans (ih h (by omega))

end
end KeyLab.Full
