import GeoPoints
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.Sublists
import Mathlib.Data.List.Sort

namespace Geo

abbrev Face := List Nat

def raw : List Face := cells.flatMap fun t => ((verts t).insertionSort (· ≤ ·)).sublists

def faces := raw.dedup

def contained (s f : Face) : Bool :=
  f.all fun i => (support i).all fun j => s.contains j

def restrict (s : Face) := faces.filter (contained s)

def counts (l : List Face) :=
  (List.range 5).map fun k => l.countP (fun f => f.length == k)

def target : Nat → List Nat
  | 0 => [1,0,0,0,0]
  | 1 => [1,1,0,0,0]
  | 2 => [1,4,3,0,0]
  | 3 => [1,12,24,13,0]
  | _ => [1,30,113,142,58]

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

theorem full : counts faces = target 4 := by decide +kernel
#print axioms full
theorem allCounts : base.sublists.all (fun s => counts (restrict s) == target s.length) = true := by
  decide +kernel

theorem uniform (s : Face) (hs : s.Sublist base) : counts (restrict s) = target s.length :=
  eq_of_beq ((List.all_eq_true.mp allCounts) s (List.mem_sublists.mpr hs))

theorem orderedCells : ∀ t ∈ cells, ((verts t).insertionSort (· ≤ ·)).Pairwise (· < ·) := by
  decide +kernel

theorem canonical (f : Face) : f ∈ faces ↔
    f.Pairwise (· < ·) ∧ ∃ t ∈ cells, f ⊆ verts t := by
  simp only [faces, List.mem_dedup, raw, List.mem_flatMap, List.mem_sublists]
  constructor
  · rintro ⟨t, ht, sub⟩
    exact ⟨(orderedCells t ht).sublist sub, t, ht, fun _ hi =>
      (List.mem_insertionSort _).mp (sub.subset hi)⟩
  · rintro ⟨hf, t, ht, sub⟩
    refine ⟨t, ht, ?_⟩
    let l := (verts t).insertionSort (· ≤ ·)
    have eq : f = l.filter (fun i => f.contains i) := by
      apply hf.eq_of_mem_iff ((orderedCells t ht).sublist (List.filter_sublist))
      intro i
      simp
      exact fun h => sub h
    exact eq ▸ List.filter_sublist (p := fun i => f.contains i) (l := l)

theorem restriction (s f : Face) : f ∈ restrict s ↔
    (f.Pairwise (· < ·) ∧ ∃ t ∈ cells, f ⊆ verts t) ∧
      ∀ i ∈ f, ∀ j ∈ base, coord (pt i) j ≠ 0 → j ∈ s := by
  simp [restrict, canonical, contained, List.all_eq_true, support, not_imp_comm, or_iff_not_imp_left]

theorem unique (s : Face) : (restrict s).Nodup :=
  (List.nodup_dedup raw).filter _

#print axioms uniform
#print axioms restriction
end Geo
