import General

namespace General
variable (s B d c : ℤ)

/-- The eight concrete minors needed in the size-four necessity argument.
Zero-based row/column labels. No quantification over all minors. -/
def eight : Prop :=
  0 ≤ (sub s B d c ![4,5] ![1,4]).det ∧
  0 ≤ (sub s B d c ![3,4] ![1,2]).det ∧
  0 ≤ (sub s B d c ![1,2] ![2,3]).det ∧
  0 ≤ (sub s B d c ![-1,0,1] ![0,2,3]).det ∧
  0 ≤ (sub s B d c ![-1,0,1] ![0,1,3]).det ∧
  0 ≤ (sub s B d c ![2,3,6,7] ![1,2,3,4]).det ∧
  0 ≤ (sub s B d c ![3,4,5,6] ![1,2,3,4]).det ∧
  0 ≤ (sub s B d c ![-1,0,1,2] ![0,1,2,3]).det

theorem extract_eight (ht : TN4 (table s B d c)) : eight s B d c := by
  unfold eight sub
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    exact ht _ (by decide) _ _ (by decide) (by decide)

theorem eight_imply_allowed (hs : 0 ≤ s) (hb : 0 ≤ B) (hd : 0 ≤ d)
    (hf : 0 < total s B d c) (ht : eight s B d c) : allowed s B d c := by
  obtain ⟨hj,hb0,hw,hu,hv,hinner,hl,hh⟩ := ht
  rw [Matrix.det_fin_two] at hj hb0
  change 0 ≤ d*d-1*1 at hj
  have hd' : 1 ≤ d := by
    by_contra! hn
    rw [show d = 0 by omega] at hj
    norm_num at hj
  rw [(inner_dets s B d c).1] at hinner
  rw [cross_det] at hl
  rw [high_det] at hh
  exact conclude s B d c hs hb hd' hf hu hv hw hinner hl hh hb0

theorem example_cross :
    (sub 2 3 2 4 ![3,4,5,6] ![1,2,3,4]).det = -232 := by
  rw [cross_det]
  norm_num [total,low]

#print axioms extract_eight
#print axioms eight_imply_allowed
#print axioms example_cross
end General
