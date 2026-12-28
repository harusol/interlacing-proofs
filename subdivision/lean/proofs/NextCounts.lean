import NextGeometry
namespace Next
open Geo

def facet (s : Face) (j : ℕ) := s.filter (· != j)

def onShell (s f : Face) := s.any fun j => contained (facet s j) f

def border (s : Face) := (restrict s).filter (onShell s)
def core (s : Face) := (restrict s).filter (fun f => !onShell s f)

def bTarget : ℕ → List ℕ
  | 0 => [0,0,0,0,0]
  | 1 => [1,0,0,0,0]
  | 2 => [1,2,0,0,0]
  | 3 => [1,9,9,0,0]
  | _ => [1,28,78,52,0]

def cTarget : ℕ → List ℕ
  | 0 => [1,0,0,0,0]
  | 1 => [0,1,0,0,0]
  | 2 => [0,2,3,0,0]
  | 3 => [0,3,15,13,0]
  | _ => [0,2,35,90,58]

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

theorem totals : base.sublists.all (fun s => counts (border s) == bTarget s.length &&
    counts (core s) == cTarget s.length) = true := by decide +kernel

theorem totals_eq {s : Face} (hs : s.Sublist base) :
    counts (border s) = bTarget s.length ∧ counts (core s) = cTarget s.length := by
  have h := List.all_eq_true.mp totals s (List.mem_sublists.mpr hs)
  simpa using h

def bVector (s : Face) := ((counts (border s)).take s.length).map Int.ofNat

def coreCount (s : Face) (i : ℕ) : ℤ := ((counts (core s))[i]?.getD 0 : ℕ)

theorem b_eq {s : Face} (hs : s.Sublist base) :
    bVector s = Strong.boundary LaceMinor.faces s.length := by
  rw [bVector,(totals_eq hs).1]
  have h : s.length ≤ 4 := hs.length_le
  generalize s.length = n at *
  interval_cases n <;> decide

theorem c_eq {s : Face} (hs : s.Sublist base) (i : ℕ) (hi : i < 5) :
    coreCount s i = Strong.carrier LaceMinor.faces s.length i := by
  rw [coreCount,(totals_eq hs).2]
  have h : s.length ≤ 4 := hs.length_le
  generalize s.length = n at *
  interval_cases n <;> interval_cases i <;> decide

#print axioms b_eq
#print axioms c_eq
end Next
