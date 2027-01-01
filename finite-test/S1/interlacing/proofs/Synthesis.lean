import GeoCarrier
import GeoBasis
import Strong
import Mathlib.Tactic.IntervalCases

namespace Synthesis
open Geo
noncomputable section

def vector (s : Face) : List ℤ :=
  ((counts (restrict s)).take (s.length+1)).map Int.ofNat

theorem restriction_eq (s : Face) (hs : s.Sublist base) :
    vector s = LaceMinor.faces s.length := by
  unfold vector
  rw [uniform s hs]
  have h : s.length ≤ 4 := hs.length_le
  generalize s.length = n at *
  interval_cases n <;> rfl

theorem geometricCounts (s : Face) (hs : s.Sublist base) :
    (restrict s).Nodup ∧
    (∀ f, f ∈ restrict s ↔ (f.Pairwise (· < ·) ∧ ∃ t ∈ cells, f ⊆ verts t) ∧ hull f ⊆ flat s) ∧
    vector s = LaceMinor.faces s.length := by
  refine ⟨unique s, fun f => ?_, restriction_eq s hs⟩
  rw [geomRestriction, canonical]

#print axioms geometricCounts
#print axioms Strong.face_array_result
#print axioms Geo.independent
end
end Synthesis
