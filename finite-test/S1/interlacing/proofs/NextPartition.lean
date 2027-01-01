import NextLaw
namespace Next
open Geo

def owner (f : Face) := base.filter (fun j => f.any fun i => coord (pt i) j != 0)

theorem owner_sub (f : Face) : (owner f).Sublist base := List.filter_sublist

theorem owner_iff {f s : Face} (hf : f ∈ faces) (hs : s.Sublist base) :
    hull f ⊆ hull s ↔ owner f ⊆ s := by
  have e := (actual (f := f) hs).symm.trans (restriction s f)
  rw [← canonical, and_iff_right hf, and_iff_right hf] at e
  rw [e]
  constructor
  · intro h j hj
    obtain ⟨hb,hj⟩ := List.mem_filter.mp hj
    obtain ⟨i,hi,ne⟩ := List.any_eq_true.mp hj
    exact h i hi j hb (bne_iff_ne.mp ne)
  · intro h i hi j hj ne
    exact h (List.mem_filter.mpr ⟨hj,List.any_eq_true.mpr ⟨i,hi,bne_iff_ne.mpr ne⟩⟩)

theorem core_iff {f s : Face} (hs : s.Sublist base) :
    f ∈ core s ↔ f ∈ faces ∧ owner f = s := by
  rw [minimal hs]
  apply and_congr_right
  intro hf
  rw [owner_iff hf hs]
  constructor
  · rintro ⟨sub,h⟩
    have h' := h _ (owner_sub f) ((owner_iff hf (owner_sub f)).mpr (fun _ hi => hi))
    have hp : base.Pairwise (· < ·) := by decide
    exact (hp.sublist (owner_sub f)).eq_of_mem_iff (hp.sublist hs) (fun _ => ⟨fun hi => sub hi,fun hi => h' hi⟩)
  · rintro rfl
    exact ⟨fun _ hi => hi,fun a ha => (owner_iff hf ha).mp⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dimension : base.sublists.all (fun s => (restrict s).all (fun f =>
    decide (f.length ≤ s.length))) = true := by decide +kernel

theorem face_size {s f : Face} (hs : s.Sublist base) (hf : f ∈ restrict s) : f.length ≤ s.length :=
  of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp dimension s (List.mem_sublists.mpr hs)) f hf)

#print axioms core_iff
#print axioms face_size
end Next
