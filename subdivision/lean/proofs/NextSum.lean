import NextPartition
namespace Next
open Geo LaceMinor

def vec (l : List Face) := (counts l).map Int.ofNat

theorem vec_entry (l : List Face) (i : ℕ) (hi : i < 5) :
    (vec l)[i]?.getD 0 = (l.countP (fun f => f.length == i) : ℤ) := by
  interval_cases i <;> rfl

theorem contribution (old : List Face) (parts : Face → List Face)
    (small : ∀ a ∈ old, a.length < 5)
    (matchCount : ∀ a ∈ old, ∀ i < 5, ((parts a).countP (fun f => f.length == i) : ℤ) =
      coreCount (repFace a.length) i) (i : ℕ) (hi : i < 5) :
    ((old.flatMap parts).countP (fun f => f.length == i) : ℤ) =
      ∑ s ∈ Finset.range 5, ((old.countP (fun f => f.length == s) : ℤ) * coreCount (repFace s) i) := by
  induction old with
  | nil => simp
  | cons a old ih =>
    have ha := small a (by simp)
    have e := matchCount a (by simp) i hi
    specialize ih (fun b h => small b (by simp [h])) (fun b h => matchCount b (by simp [h]))
    simp only [List.flatMap_cons,List.countP_append,Nat.cast_add,e,ih,List.countP_cons,
      beq_iff_eq,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,add_mul,ite_mul,one_mul,zero_mul,
      Finset.sum_add_distrib,Finset.sum_ite_eq, Finset.mem_range,if_pos ha]
    rw [add_comm]

theorem face_law (old new : List Face) (parts : Face → List Face)
    (small : ∀ a ∈ old, a.length < 5)
    (partition : new.Perm (old.flatMap parts))
    (matchCount : ∀ a ∈ old, ∀ i < 5, ((parts a).countP (fun f => f.length == i) : ℤ) =
      coreCount (repFace a.length) i) : vec new = refineVector (vec old) := by
  unfold vec counts
  rw [List.map_map]
  apply List.map_congr_left
  intro i hi
  change (new.countP (fun f => f.length == i) : ℤ) =
      ∑ s ∈ Finset.range 5, ((vec old)[s]?.getD 0) * coreCount (repFace s) i
  rw [List.Perm.countP_eq _ partition,contribution old parts small matchCount i (List.mem_range.mp hi)]
  apply Finset.sum_congr rfl
  intro s hs
  rw [vec_entry old s (Finset.mem_range.mp hs)]

theorem split {s : Face} (hs : s.Sublist base) :
    (restrict s).Perm (s.sublists.flatMap core) := by
  have hd : s.sublists.Nodup := (List.Nodup.sublist hs (by decide : base.Nodup)).sublists
  have hn : (s.sublists.flatMap core).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun a _ => (unique a).filter _,?_⟩
    apply List.Pairwise.imp_of_mem _ hd
    intro a b ha hb hab f hfa hfb
    have a' := ((core_iff ((List.mem_sublists.mp ha).trans hs)).mp hfa).2
    have b' := ((core_iff ((List.mem_sublists.mp hb).trans hs)).mp hfb).2
    exact hab (a'.symm.trans b')
  rw [List.perm_ext_iff_of_nodup (unique _) hn]
  intro f
  rw [actual hs,List.mem_flatMap]
  constructor
  · rintro ⟨hf,hsub⟩
    have sub := (owner_iff hf hs).mp hsub
    have hp : base.Pairwise (· < ·) := by decide
    have he : owner f = s.filter (owner f).contains := by
      apply (hp.sublist (owner_sub f)).eq_of_mem_iff ((hp.sublist hs).filter _)
      intro i; simp; exact fun hi => sub hi
    refine ⟨owner f,List.mem_sublists.mpr ?_,(core_iff (owner_sub f)).mpr ⟨hf,rfl⟩⟩
    rw [he]; exact List.filter_sublist
  · rintro ⟨a,ha,hfa⟩
    have h := List.mem_sublists.mp ha
    obtain ⟨hf,hf'⟩ := (core_iff (h.trans hs)).mp hfa
    exact ⟨hf,(owner_iff hf hs).mpr (hf'.symm ▸ h.subset)⟩

#print axioms face_law
#print axioms split
end Next
