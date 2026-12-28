import Complete

/-!
The leftmost two roots directly preclude interlacing.
This proof does not use the moment obstruction or the three sampled values.
-/
namespace KeyLab
noncomputable section
open Polynomial Full Example29

lemma Sandwich.first_le {u v : List ℝ} {b x : ℝ} (h : Sandwich u b v)
    (hx : x ∈ u) : b ≤ x := by
  induction h with
  | nil b => simp at hx
  | step h h' _ ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h
    exact h.trans (h'.trans (ih hx))

theorem InterlacesUp.first_le {f g : ℝ[X]} (h : InterlacesUp f g) :
    ∃ b ∈ g.roots, ∀ x ∈ f.roots, b ≤ x := by
  obtain ⟨_,_,u,b,v,hf,hg,hs⟩ := h
  rw [← hf, ← hg]
  exact ⟨b,List.mem_cons_self ..,fun _ hx => hs.first_le hx⟩

/-- The least root belongs to f. The next root belongs to g. -/
def LeftmostPair (f g : ℝ[X]) : Prop :=
  ∃ a ∈ f.roots, ∃ b ∈ g.roots, a < b ∧
    (∀ x ∈ f.roots, x ≠ a → b < x) ∧ (∀ y ∈ g.roots, b ≤ y)

theorem Full.OuterReversal.first_pair {f g : ℝ[X]} (h : OuterReversal f g) :
    LeftmostPair f g := by
  obtain ⟨r,_,hd,hf,hg⟩ := h
  have lo : lowerSlot 794 = true := by decide +kernel
  have hi : lowerSlot 793 = false := by decide +kernel
  unfold LeftmostPair
  rw [hf,hg]
  refine ⟨r 794,?_,r 793,?_,hd 793 794 (by decide) (by decide),?_,?_⟩
  · exact List.mem_map.mpr ⟨794,(low_mem _).mpr ⟨by decide,lo⟩,rfl⟩
  · exact List.mem_map.mpr ⟨793,(high_mem _).mpr ⟨by decide,hi⟩,rfl⟩
  · intro x hx hne
    obtain ⟨i,hm,rfl⟩ := List.mem_map.mp (show x ∈ lowIndices.map r from hx)
    obtain ⟨hit,hslot⟩ := (low_mem i).mp hm
    have hn : i ≠ 793 := by
      rintro rfl
      rw [hi] at hslot
      exact (by decide : false ≠ true) hslot
    have hn' : i ≠ 794 := fun he => hne (congrArg r he)
    exact hd i 793 (by omega) (by decide)
  intro y hy
  obtain ⟨i,hm,rfl⟩ := List.mem_map.mp (show y ∈ highIndices.map r from hy)
  obtain ⟨hit,hslot⟩ := (high_mem i).mp hm
  have hn : i ≠ 794 := by
    rintro rfl
    rw [lo] at hslot
    exact (by decide : true ≠ false) hslot
  by_cases he : i = 793
  · rw [he]
  exact (hd i 793 (by omega) (by decide)).le

theorem LeftmostPair.not_interlaces_up {f g : ℝ[X]} (h : LeftmostPair f g) :
    ¬ InterlacesUp f g := by
  obtain ⟨a,ha,b,_,hab,_,hb⟩ := h
  intro h'
  obtain ⟨y,hy,he⟩ := h'.first_le
  exact hab.not_ge ((hb y hy).trans (he a ha))

theorem Full.Joint.not_interlaces {f g : ℝ[X]} (h : Joint f g) : ¬ Interlaces f g := by
  rintro (⟨_,hi⟩ | ⟨hd,_⟩)
  · exact h.2.2.2.2.2.first_pair.not_interlaces_up hi
  rw [h.1,h.2.1] at hd
  exact (by decide : 397 ≠ 398) hd

/-- A nonempty proper initial segment is preserved, i.e. a direct-sum cut. -/
def HasCut (n : ℕ) (z : Perm) : Prop :=
  ∃ m, 0 < m ∧ m < n ∧ ∀ i, i < m → z i < m

lemma cut_iff {z : Perm} (hz : InRank 29 z) (h₀ : z 0 = 28) (n : ℕ) :
    HasCut n z ↔ 29 < n := by
  constructor
  · rintro ⟨m,hm,hn,h⟩
    have hb := h 0 hm
    rw [h₀] at hb
    omega
  exact fun h => ⟨29,by decide,h,fun _ hi => hz.lt hi⟩

/-- An explicit witness at each rank, with generating functions for every
reduced word, positive coefficients and the exact leftmost order. -/
theorem all_ge_29_explicit (n : ℕ) (hn : 29 ≤ n) :
    let f := keyH (w_rank.weaken hn)
    let g := keyH (u_rank.weaken hn)
    LeftCover n w u ∧ u = left 18 w ∧ invCount n w = 398 ∧ invCount n u = 399 ∧
    (HasCut n w ↔ 29 < n) ∧ (HasCut n u ↔ 29 < n) ∧
    (∀ a, Reduced a → perm a = w → (f : PowerSeries ℝ) =
      PowerSeries.mk (fun k => (P n a k : ℝ)) * (1-PowerSeries.X)^399) ∧
    (∀ a, Reduced a → perm a = u → (g : PowerSeries ℝ) =
      PowerSeries.mk (fun k => (P n a k : ℝ)) * (1-PowerSeries.X)^400) ∧
    (∀ i, i ≤ 397 → 0 < f.coeff i) ∧ (∀ i, i ≤ 398 → 0 < g.coeff i) ∧
    Joint f g ∧ LeftmostPair f g ∧ ¬ Interlaces f g := by
  have hw := (invCount_append_fixed w_rank hn).trans w_length
  have hu := (invCount_append_fixed u_rank hn).trans u_length
  refine ⟨cover.weaken hn,rfl,hw,hu,cut_iff w_rank (by decide +kernel) n,
    cut_iff u_rank (by decide +kernel) n,?_,?_,?_⟩
  · intro a ha he
    rw [keyH_spec (w_rank.weaken hn) ha he, hw]
  · intro a ha he
    rw [keyH_spec (u_rank.weaken hn) ha he, hu]
  rw [keyH_append_fixed w_rank hn, keyH_append_fixed u_rank hn]
  exact ⟨lower_positive, upper_positive, joint, joint_order.first_pair, joint.not_interlaces⟩

end
end KeyLab
