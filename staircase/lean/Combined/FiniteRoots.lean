import Combined.Pattern
import Combined.FullDegree
import FiniteKey

/-!
Converting the certified roots at rank 29 into a single ascending finite
sequence. The finite-variable theorem displays the actual permutations.
-/
namespace Staircase
noncomputable section
open Polynomial

variable {m n : ℕ} {f g : ℝ[X]}

lemma row_pad {z : KeyLab.Perm} (hz : KeyLab.InRank m z) (hm : m ≤ n) :
    row (restrict (hz.weaken hm)) = KeyLab.oneLine m z ++ List.range' (m+1) (n-m) := by
  have e : row (restrict (hz.weaken hm)) = (List.range n).map (fun j => z j + 1) :=
    ofFn_range (n := n) (fun j => z j + 1)
  rw [e,KeyLab.oneLine,show List.range n = List.range (m+(n-m)) by rw [Nat.add_sub_of_le hm],
    List.range_add,List.map_append,List.map_map,List.range'_eq_map_range]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply,hz _ (show m ≤ m+i by omega)]
  omega

lemma indecomp_pad {z : KeyLab.Perm} (hz : KeyLab.InRank m z) (h₀ : z 0 + 1 = m)
    (hm : m ≤ n) : Indecomposable (restrict (hz.weaken hm)) ↔ n = m := by
  rw [indecomp_restrict]
  constructor
  · intro hi
    by_contra he
    obtain ⟨i,hi,hi'⟩ := hi m (by omega) (by omega)
    exact (hz.lt hi).not_ge hi'
  intro he r hr hr'
  exact ⟨0,hr,by omega⟩

section Reverse
open KeyLab.Full

lemma reverse_slot (i : Fin 795) : lowerSlot (794-i.val) = true ↔ LowerSlot i.val := by
  unfold lowerSlot LowerSlot
  split <;> simp only [beq_iff_eq] <;> omega

lemma reverse_index {k : ℕ} (hk : k < 795) : ∃ i : Fin 795, 794-i.val = k :=
  ⟨⟨794-k,by omega⟩,by change 794-(794-k) = k; omega⟩

theorem ascending_order (h : Joint f g) : OneReversal 397 f g := by
  obtain ⟨df,dg,_,_,_,r,hs,hd,hf,hg⟩ := h
  refine ⟨by decide,df,dg,(fun i : Fin 795 => r (794-i.val)),?_,?_,?_,?_⟩
  · intro i j hij
    change i.val < j.val at hij
    exact hd _ _ (by omega) (by omega)
  · intro i
    exact hs _ (by omega)
  · intro x
    rw [hf]
    constructor
    · intro hx
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp (show x ∈ lowIndices.map r from hx)
      obtain ⟨hlt,hslot⟩ := (low_mem k).mp hk
      obtain ⟨i,hi⟩ := reverse_index hlt
      exact ⟨i,(reverse_slot i).mp (by rw [hi]; exact hslot),congrArg r hi⟩
    rintro ⟨i,hi,rfl⟩
    exact List.mem_map.mpr ⟨794-i.val,(low_mem _).mpr
      ⟨by omega,(reverse_slot i).mpr hi⟩,rfl⟩
  intro x
  rw [hg]
  constructor
  · intro hx
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp (show x ∈ highIndices.map r from hx)
    obtain ⟨hlt,hslot⟩ := (high_mem k).mp hk
    obtain ⟨i,hi⟩ := reverse_index hlt
    refine ⟨i,?_,congrArg r hi⟩
    rw [← reverse_slot,hi]
    exact Bool.eq_false_iff.mp hslot
  rintro ⟨i,hi,rfl⟩
  exact List.mem_map.mpr ⟨794-i.val,(high_mem _).mpr
    ⟨by omega,Bool.eq_false_iff.mpr (mt (reverse_slot i).mp hi)⟩,rfl⟩

end Reverse

open KeyLab.Example29

/-- The same pair of simple-rooted numerators in every rank from 29.
The appended fixed points make the permutations decomposable above 29.
The failure of interlacing follows directly from the first two roots. -/
theorem every_rank_simple (n : ℕ) (hn : 29 ≤ n) :
    ∃ (v z : Equiv.Perm (Fin n)) (f h : Polynomial ℝ),
      row v = [29,28,27,26,25,24,23,19,18,20,22,21,17,16,15,14,13,
        12,11,10,9,8,7,6,5,4,3,2,1] ++ List.range' 30 (n-29) ∧
      row z = [29,28,27,26,25,24,23,20,18,19,22,21,17,16,15,14,13,
        12,11,10,9,8,7,6,5,4,3,2,1] ++ List.range' 30 (n-29) ∧
      LeftStep v z ∧ z = simple (n := n) ⟨18,by omega⟩ * v ∧
      (Indecomposable v ↔ n = 29) ∧ (Indecomposable z ↔ n = 29) ∧
      inversions v = 398 ∧ inversions z = 399 ∧ Numerator v f ∧ Numerator z h ∧
      f.natDegree = 397 ∧ h.natDegree = 398 ∧
      (∀ i, i ≤ 397 → 0 < f.coeff i) ∧ (∀ i, i ≤ 398 → 0 < h.coeff i) ∧
      f.Splits ∧ h.Splits ∧ f.roots.card = 397 ∧ h.roots.card = 398 ∧
      f.roots.Nodup ∧ h.roots.Nodup ∧ (∀ x ∈ f.roots, x < 0) ∧
      (∀ x ∈ h.roots, x < 0) ∧ (∀ x ∈ f.roots, x ∉ h.roots) ∧
      OneReversal 397 f h ∧
      (∃ a ∈ f.roots, ∃ b ∈ h.roots, a < b ∧
        (∀ x ∈ f.roots, x ≠ a → b < x) ∧ (∀ y ∈ h.roots, b ≤ y)) ∧
      ¬ Interlaces f h := by
  have hx := w_rank.weaken hn
  have hy := u_rank.weaken hn
  have hc := cover.weaken hn
  have iw := (KeyLab.invCount_append_fixed w_rank hn).trans w_length
  have iu := (KeyLab.invCount_append_fixed u_rank hn).trans u_length
  obtain ⟨pf,ph,hj⟩ := FromList.root_data hn
  have ho := ascending_order hj
  obtain ⟨df,dh,⟨sf,nf,lf⟩,⟨sh,nh,lh⟩,hdis,_⟩ := hj
  refine ⟨restrict hx,restrict hy,KeyLab.keyH hx,KeyLab.keyH hy,?_,?_,
    (step_restrict hx hy).mpr hc,?_,indecomp_pad w_rank (by decide +kernel) hn,
    indecomp_pad u_rank (by decide +kernel) hn,(inv_restrict hx).trans iw,
    (inv_restrict hy).trans iu,(numerator_restrict hx _).mpr rfl,
    (numerator_restrict hy _).mpr rfl,df,dh,pf,ph,sf,sh,
    (splits_iff_card_roots.mp sf).trans df,(splits_iff_card_roots.mp sh).trans dh,
    nf,nh,lf,lh,hdis,ho,ho.leftmost,ho.not_interlaces⟩
  · exact (row_pad w_rank hn).trans (by rw [w_values])
  · exact (row_pad u_rank hn).trans (by rw [u_values])
  apply extend_injective
  rw [extend_left,extend_restrict,extend_restrict]
  rfl

end
end Staircase
