import Synthesis
import Mathlib.Analysis.Convex.Combination

namespace Next
open Geo Finset
noncomputable section

def Weights (s : Face) (x : Space) :=
  ∃ w : ℕ → ℝ, (∀ i ∈ s.toFinset, 0 ≤ w i) ∧
    (∑ i ∈ s.toFinset, w i) = 1 ∧ (∑ i ∈ s.toFinset, w i • pos i) = x

theorem weights {s : Face} {x : Space} (hx : x ∈ hull s) : Weights s x := by
  suffices hull s ⊆ {y | Weights s y} from this hx
  apply convexHull_min
  · rintro _ ⟨i, hi, rfl⟩
    change i ∈ s at hi
    refine ⟨fun j => if i = j then 1 else 0, ?_, ?_, ?_⟩
    · intro j _; by_cases h : i = j <;> simp [h]
    · simp [hi]
    · simp [ite_smul, hi]
  · rintro x ⟨u, hu, eu, rfl⟩ y ⟨v, hv, ev, rfl⟩ a b ha hb he
    refine ⟨fun i => a*u i+b*v i,
      fun i hi => add_nonneg (mul_nonneg ha (hu i hi)) (mul_nonneg hb (hv i hi)), ?_, ?_⟩
    · rw [sum_add_distrib, ← mul_sum, ← mul_sum, eu, ev, mul_one, mul_one, he]
    · simp only [add_smul, mul_smul, sum_add_distrib, smul_sum]

theorem vertex {s : Face} {i : ℕ} (h : i ∈ s) : pos i ∈ hull s :=
  subset_convexHull ℝ _ ⟨i, h, rfl⟩

def child (s : Face) (v i : ℕ) := v :: s.filter (· != i)

theorem star {s a : Face} {x : Space} {v : ℕ} (sub : a ⊆ s)
    (hv : pos v ∈ hull a) (hx : x ∈ hull s) : ∃ i ∈ a, x ∈ hull (child s v i) := by
  obtain ⟨w,hw,ew,ex⟩ := weights hx
  obtain ⟨q,hq,eq,ev⟩ := weights hv
  let t := s.toFinset
  let u := a.toFinset
  have hu : u ⊆ t := fun i hi => List.mem_toFinset.mpr (sub (List.mem_toFinset.mp hi))
  let p := fun j => if j ∈ u then q j else 0
  have hp (j : ℕ) : 0 ≤ p j := by unfold p; split <;> [apply hq _ ‹_›; exact le_rfl]
  have ep : ∑ j ∈ t, p j = 1 := by
    rw [← eq, ← sum_subset hu (f := p) (fun j _ hj => if_neg hj)]
    exact sum_congr rfl fun j hj => if_pos hj
  have vp : ∑ j ∈ t, p j • pos j = pos v := by
    rw [← ev, ← sum_subset hu (f := fun j => p j • pos j) (fun j _ hj => by simp [p,hj])]
    exact sum_congr rfl fun j hj => by rw [show p j = q j from if_pos hj]
  let b := t.filter fun j => 0 < p j
  have hb : b.Nonempty := by
    by_contra hn
    have ez : ∑ j ∈ t, p j = 0 := sum_eq_zero fun j hj =>
      le_antisymm (le_of_not_gt fun h => hn ⟨j,mem_filter.mpr ⟨hj,h⟩⟩) (hp j)
    exact one_ne_zero (ep.symm.trans ez)
  obtain ⟨i, hi, hmin⟩ := exists_min_image b (fun j => w j / p j) hb
  obtain ⟨hit,hip⟩ := mem_filter.mp hi
  have hia : i ∈ a := by
    by_contra ho
    simp [p,u,ho] at hip
  refine ⟨i,hia,?_⟩
  let c := w i / p i
  have hc : 0 ≤ c := div_nonneg (hw i hit) hip.le
  let z := fun j => w j - c*p j
  have hz : ∀ j ∈ t, 0 ≤ z j := by
    intro j hj
    apply sub_nonneg.mpr
    rcases (hp j).eq_or_lt with h|h
    · rw [← h, mul_zero]; exact hw j hj
    · exact (le_div_iff₀ h).mp (hmin j (mem_filter.mpr ⟨hj,h⟩))
  have zi : z i = 0 := sub_eq_zero.mpr (div_mul_cancel₀ (w i) hip.ne').symm
  have ez : ∑ j ∈ t, z j = 1-c := by
    unfold z
    rw [sum_sub_distrib, ← mul_sum, ep, mul_one, ew]
  have vz : ∑ j ∈ t, z j • pos j = x - c • pos v := by
    unfold z
    simp only [sub_smul, mul_smul, sum_sub_distrib, ← smul_sum, vp]
    rw [ex]
  let y := fun j => if j = i then pos v else pos j
  let r := fun j => if j = i then c else z j
  have re (j) : r j = z j + if i = j then c else 0 := by
    by_cases h : j = i <;> simp [r,h,zi,Ne.symm]
  have ry (j) : r j • y j = z j • pos j + if i = j then c • pos v else 0 := by
    by_cases h : j = i <;> simp [r,y,h,zi,Ne.symm]
  have er : ∑ j ∈ t, r j = 1 := by simp only [re,sum_add_distrib,ez,sum_ite_eq,if_pos hit,sub_add_cancel]
  have xr : ∑ j ∈ t, r j • y j = x := by simp only [ry,sum_add_distrib,vz,sum_ite_eq,if_pos hit,sub_add_cancel]
  rw [← xr]
  apply (convex_convexHull ℝ _).sum_mem _ er
  · intro j hj
    have hjs : j ∈ s := List.mem_toFinset.mp hj
    unfold y
    split <;> apply vertex <;> simp [child, *]
  · intro j hj; unfold r; split <;> [exact hc; exact hz j hj]

#print axioms star
end
end Next
