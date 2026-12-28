import NextCounts
import NextMeet
namespace Next
open Geo

theorem onShell_iff {s f : Face} (hs : s.Sublist base) (hf : f ∈ faces) :
    onShell s f = true ↔ ∃ j ∈ s, hull f ⊆ hull (facet s j) := by
  simp only [onShell,List.any_eq_true]
  apply exists_congr
  intro j
  have ht : (facet s j).Sublist base := List.filter_sublist.trans hs
  have e := actual (f := f) ht
  simpa [restrict,hf] using (and_congr_right (a := j ∈ s) fun _ => e)

theorem boundaryFaces {s f : Face} (hs : s.Sublist base) :
    f ∈ border s ↔ f ∈ faces ∧ ∃ j ∈ s, hull f ⊆ hull (facet s j) := by
  rw [border,List.mem_filter,actual hs]
  constructor
  · rintro ⟨⟨hf,_⟩,h⟩; exact ⟨hf,(onShell_iff hs hf).mp h⟩
  · rintro ⟨hf,h⟩
    refine ⟨⟨hf,?_⟩,(onShell_iff hs hf).mpr h⟩
    obtain ⟨j,_,hj⟩ := h
    exact hj.trans (mono List.filter_sublist.subset)

theorem minimal {s f : Face} (hs : s.Sublist base) :
    f ∈ core s ↔ f ∈ faces ∧ hull f ⊆ hull s ∧
      ∀ a : Face, a.Sublist base → hull f ⊆ hull a → s ⊆ a := by
  rw [core,List.mem_filter,actual hs,Bool.not_eq_true',← Bool.not_eq_true]
  constructor
  · rintro ⟨⟨hf,sub⟩,hn⟩
    refine ⟨hf,sub,?_⟩
    intro a ha hfa j hj
    by_contra hja
    apply hn
    apply (onShell_iff hs hf).mpr
    refine ⟨j,hj,?_⟩
    rw [← onFace (s := facet s j) (List.filter_sublist.trans hs)]
    rw [← onFace hs] at sub
    rw [← onFace ha] at hfa
    intro x hx
    refine ⟨(sub hx).1,?_⟩
    intro k hk
    by_cases he : k.val = j
    · exact (hfa hx).2 k (he ▸ hja)
    · exact (sub hx).2 k (by simpa [facet,he] using hk)
  · rintro ⟨hf,sub,small⟩
    refine ⟨⟨hf,sub⟩,fun hb => ?_⟩
    obtain ⟨j,hj,h⟩ := (onShell_iff hs hf).mp hb
    have hmem := small (facet s j) (List.filter_sublist.trans hs) h hj
    simp [facet] at hmem

theorem coreCount_eq {s : Face} (i : ℕ) (hi : i < 5) :
    coreCount s i = ((core s).countP (fun f => f.length == i) : ℤ) := by
  suffices ∀ l : List Face, ((counts l)[i]?.getD 0) = l.countP (fun f => f.length == i) by
    exact congrArg Int.ofNat (this (core s))
  intro l
  interval_cases i <;> rfl

#print axioms minimal
#print axioms boundaryFaces
end Next
