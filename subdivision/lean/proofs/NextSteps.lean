import NextStar
namespace Next
open Geo Synthesis

abbrev Step := ℕ × Face

def refineCell (d : Step) (s : Face) : List Face :=
  if d.2.all s.contains then d.2.map (child s d.1) else [s]

def run : List Step → List Face → List Face
  | [], ss => ss
  | d :: ds, ss => run ds (ss.flatMap (refineCell d))

def corners : Tet → List Step
  | (a,b,c,o) => [(o,[a,b,c])]

def trisect : Tri → List Step
  | (a,b,p) => [(p,[a,b]),(p+1,[p,b])]

def inserts : Tet → List Step
  | (a,b,_,o) => [(o+1,[a,o,first a b]),(o+2,[a,o,o+1])]

def schedule : List Step := [(28,base)] ++ sides.flatMap corners ++
  edges.flatMap trisect ++ sides.flatMap inserts ++ [(29,[28,4])]

theorem ends : (run schedule [base]).all (fun f =>
    cells.any fun t => f.all (verts t).contains) = true := by decide +kernel

#print axioms ends
def nodes (d : Step) :=
  if edges.any (fun e => e.2.2 == d.1) then d.2.headD 0 :: d.2 else d.2

def balanced (d : Step) :=
  let l := nodes d
  l.length != 0 && l.all d.2.contains && base.all (fun j =>
    (l.map fun i => coord (pt i) j).sum == l.length * coord (pt d.1) j)

theorem checkSteps : schedule.all balanced = true := by decide +kernel
#print axioms checkSteps
theorem validStep (d : Step) (hd : d ∈ schedule) : pos d.1 ∈ hull d.2 := by
  have h := List.all_eq_true.mp checkSteps d hd
  simp only [balanced, Bool.and_eq_true, bne_iff_ne, List.all_eq_true, List.contains_iff_mem,
    beq_iff_eq] at h
  obtain ⟨⟨hn,hm⟩,hs⟩ := h
  let l := nodes d
  have hn' : (l.length : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  let w := fun _ : Fin l.length => (l.length : ℝ)⁻¹
  have hw : ∑ i, w i = 1 := by simp [w,hn']
  have e : ∑ i, w i • pos (l.get i) = pos d.1 := by
    funext j
    have hj : j.val ∈ base := by fin_cases j <;> decide
    have eq : ∑ i : Fin l.length, coord (pt (l.get i)) j.val =
        l.length * coord (pt d.1) j.val := by
      rw [← List.sum_ofFn, show (fun i => coord (pt (l.get i)) j.val) =
        (fun a => coord (pt a) j.val) ∘ l.get by rfl, ← List.map_ofFn, List.ofFn_get]
      exact hs _ hj
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, w, pos, ← Finset.mul_sum,
      ← Nat.cast_sum, eq, Nat.cast_mul, inv_mul_cancel_left₀ hn']
  rw [← e]
  exact (convex_convexHull ℝ _).sum_mem (fun _ _ => by unfold w; positivity) hw
    (fun i _ => vertex (hm _ (List.get_mem l i)))

theorem run_cover (ds : List Step) (sub : ds ⊆ schedule) (ss : List Face) (x : Space)
    (hx : ∃ s ∈ ss, x ∈ hull s) : ∃ f ∈ run ds ss, x ∈ hull f := by
  induction ds generalizing ss with
  | nil => exact hx
  | cons d ds ih =>
    apply ih (fun _ hi => sub (List.mem_cons_of_mem _ hi))
    obtain ⟨s,hs,hx⟩ := hx
    by_cases h : d.2.all s.contains = true
    · have hsub : d.2 ⊆ s := fun i hi => List.contains_iff_mem.mp (List.all_eq_true.mp h i hi)
      obtain ⟨i,hi,he⟩ := star hsub (validStep d (sub (by simp))) hx
      refine ⟨_,List.mem_flatMap.mpr ⟨s,hs,?_⟩,he⟩
      rw [refineCell, if_pos h]
      exact List.mem_map.mpr ⟨i,hi,rfl⟩
    · exact ⟨s,List.mem_flatMap.mpr ⟨s,hs,by simp [refineCell,h]⟩,hx⟩

theorem cover {x : Space} (hx : x ∈ hull base) : ∃ t ∈ cells, x ∈ hull (verts t) := by
  obtain ⟨f,hf,hx⟩ := run_cover schedule (fun _ h => h) [base] x ⟨base,by simp,hx⟩
  obtain ⟨t,ht,h⟩ := List.any_eq_true.mp (List.all_eq_true.mp ends f hf)
  exact ⟨t,ht,convexHull_mono (Set.image_mono (fun i hi =>
    List.contains_iff_mem.mp (List.all_eq_true.mp h i hi))) hx⟩

#print axioms cover
end Next
