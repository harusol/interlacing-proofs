import Infinite.Batch

/-! A local comparison on each supported input lifts to the two finite sums. -/
namespace KeyLab.Unbounded
noncomputable section
open Kernel Sparse

abbrev Effect := ℕ → ℤ → ℤ

lemma tape_eq_sum (f : Effect) (t : Tape) :
    tapeSum f t = ((unpack t).map fun p => f p.1 p.2).sum := by
  let F := fun a : Raw => (a.terms.map fun p => f p.1 p.2).sum
  have ha (x y : Raw) : F (x+y) = F x + F y := by
    change ((x.terms ++ y.terms).map _).sum = _
    simp [F]
  change tapeSum f t = F (tapeSum (fun h c => (⟨[(h,c)]⟩ : Raw)) t)
  rw [tape_map F rfl ha]
  simp [F]

lemma tape_mono {f g : Effect} {t : Tape}
    (h : ∀ a c, (a,c) ∈ unpack t → f a c ≤ g a c) :
    tapeSum f t ≤ tapeSum g t := by
  rw [tape_eq_sum,tape_eq_sum]
  generalize unpack t = u at h ⊢
  induction u with
  | nil => exact le_rfl
  | cons p u ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
    exact add_le_add (h _ _ (List.mem_cons_self ..))
      (ih (fun a c k => h a c (List.mem_cons_of_mem _ k)))

lemma tape_congr {f g : Effect} {t : Tape}
    (h : ∀ a c, (a,c) ∈ unpack t → f a c = g a c) :
    tapeSum f t = tapeSum g t :=
  le_antisymm (tape_mono fun a c k => (h a c k).le) (tape_mono fun a c k => (h a c k).ge)

lemma tape_abs (f : Effect) (t : Tape) :
    |tapeSum f t| ≤ tapeSum (fun a c => |f a c|) t := by
  rw [tape_eq_sum,tape_eq_sum]
  generalize unpack t = u
  induction u with
  | nil => simp
  | cons p u ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
    exact (abs_add_le _ _).trans (add_le_add le_rfl ih)

lemma tape_mul (f : Effect) (t : Tape) (x : ℤ) :
    tapeSum f t * x = tapeSum (fun a c => f a c * x) t :=
  tape_map (fun v : ℤ => v*x) (zero_mul _) (fun a b => add_mul a b x) f t

lemma tape_sub (f g : Effect) (t : Tape) :
    tapeSum f t - tapeSum g t = tapeSum (fun a c => f a c - g a c) t := by
  rw [tape_eq_sum,tape_eq_sum,tape_eq_sum]
  generalize unpack t = u
  induction u with
  | nil => simp
  | cons p u ih =>
    simp only [List.map_cons,List.sum_cons,← ih]
    ring

lemma acceptable {t : Tape} (hv : valid t = true) {h : ℕ} {c : ℤ}
    (hm : (h,c) ∈ unpack t) : supported h = true := by
  rw [valid,List.all_eq_true] at hv
  simpa only [forceN_eq] using hv (h,c) hm

lemma packed_lt {h : ℕ} (hp : supported h = true) : h < 16^10 := by
  rw [supported,Bool.and_eq_true, Bool.and_eq_true] at hp
  exact of_decide_eq_true hp.1.1

lemma under_leader {h : ℕ} (hp : supported h = true) {i : ℕ} (hi : i < 10) :
    digit h i ≤ digit leader i := by
  rw [supported,Bool.and_eq_true,Bool.and_eq_true,List.all_eq_true] at hp
  exact of_decide_eq_true (hp.1.2 i (List.mem_range.mpr hi))

lemma defects {h : ℕ} (hp : supported h = true) (he : ¬(h = leader ∨ h = runner)) :
    ∃ i j, i < j ∧ j < 4 ∧ digit h i < 3 ∧ digit h j < 3 := by
  rw [supported,Bool.and_eq_true] at hp
  have ht := hp.2
  simp only [he,decide_false,Bool.false_or,thin,List.any_eq_true,List.mem_range,
    decide_eq_true_eq] at ht
  obtain ⟨i,_,j,hj,hij,hi,hj'⟩ := ht
  exact ⟨i,j,hij,hj,hi,hj'⟩

def wgt (n m h : ℕ) : ℤ := fastVand n m h
def M (n m : ℕ) := wgt n m leader
def L (n m : ℕ) := wgt n m runner
def massAt (t : Tape) (n m : ℕ) := tapeSum (fun h c => |c*wgt n m h|) t
def residue (t : Tape) (n m : ℕ) := tapeSum (fun h c => residual h (c*wgt n m h)) t

lemma residual_eq (h : ℕ) (v : ℤ) :
    residual h v = if h = leader ∨ h = runner then 0 else |v| := by
  simp only [residual,Int.natCast_natAbs]

lemma residual_mul {x : ℤ} (hx : 0 ≤ x) (h : ℕ) (v : ℤ) :
    residual h (v*x) = residual h v*x := by
  rw [residual_eq,residual_eq]
  split
  · rw [zero_mul]
  rw [abs_mul,abs_of_nonneg hx]

lemma exact_eq (t : Tape) (n m : ℕ) :
    exactSample t n m = tapeSum (fun h c => c * wgt n m h) t := by
  simp only [exactSample,forceN_eq,wgt]

lemma mass_estimate (t : Tape) (n m : ℕ) : |exactSample t n m| ≤ massAt t n m := by
  rw [exact_eq]
  exact tape_abs _ _

lemma residue_estimate (t : Tape) (n m : ℕ) :
    |exactSample t n m - coeff t leader * M n m - coeff t runner * L n m| ≤ residue t n m := by
  rw [exact_eq,coeff,coeff,tape_mul,tape_mul,tape_sub,tape_sub]
  refine (tape_abs _ _).trans (tape_mono ?_)
  intro h c _
  rw [residual_eq]
  by_cases ha : h = leader
  · subst h
    simp [M, show leader ≠ runner by decide]
  by_cases hb : h = runner
  · subst h
    simp [L,ha]
  simp [ha,hb]

lemma third_eq (t : Tape) : (third t : ℤ) = massAt t 29 3 := by
  rw [third,tape_map (fun x : ℕ => (x : ℤ)) (by simp) (fun _ _ => Nat.cast_add _ _)]
  simp only [massAt,wgt,forceN_eq,Nat.cast_mul,Int.natCast_natAbs,abs_mul]

theorem batch_mass {t : Tape} (hv : valid t = true) {m : ℕ} (hm : 0 < m) :
    massAt t 29 m = value (batch m t) 0 * common 29 m := by
  rw [initial_value,tape_mul]
  apply tape_congr
  intro h c hx
  rw [wgt,factor (by decide) (packed_lt (acceptable hv hx)),← mul_assoc, abs_mul,
    abs_of_pos (common_pos 29 hm)]

theorem batch_residue {t : Tape} (hv : valid t = true) {m : ℕ} (hm : 0 < m) :
    residue t 100 m = value (batch m t) 72 * common 100 m := by
  rw [last_value,tape_mul]
  apply tape_congr
  intro h c hx
  rw [wgt,factor (by decide) (packed_lt (acceptable hv hx)),← mul_assoc,
    residual_mul (common_pos 100 hm).le]

theorem batch_sample {t : Tape} (hv : valid t = true) {i : ℕ} (hi : i < 71) (m : ℕ) :
    exactSample t (29+i) m = value (batch m t) (i+1) * common (29+i) m := by
  rw [exact_eq,sample_value t m hi,tape_mul]
  apply tape_congr
  intro h c hx
  rw [wgt,factor (by omega) (packed_lt (acceptable hv hx)),mul_assoc]

end
end KeyLab.Unbounded
