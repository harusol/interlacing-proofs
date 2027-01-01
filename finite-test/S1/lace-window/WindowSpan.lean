import WindowCorner
import Mathlib.Data.Finset.Sort

/-! A shortest negative minor annihilates every intervening row, including
those skipped by the minor, against its first cofactor vector. -/
noncomputable section
namespace LaceWindow
open Matrix Finset
variable {n : ℕ} {A : Matrix ℤ ℤ ℚ}

def MinorOK (A : Matrix ℤ ℤ ℚ) (n : ℕ) : Prop :=
  ∀ r c : Fin n → ℤ, StrictMono r → StrictMono c → 0 ≤ (A.submatrix r c).det

def SpanOK (A : Matrix ℤ ℤ ℚ) (n : ℕ) (d : ℤ) : Prop :=
  ∀ r c : Fin (n+1) → ℤ, StrictMono r → StrictMono c →
    r (Fin.last n) - r 0 < d → 0 ≤ (A.submatrix r c).det

theorem good_faces {r c : Fin (n+1) → ℤ} (hr : StrictMono r) (hc : StrictMono c)
    (h : MinorOK A n) : GoodFaces (A.submatrix r c) :=
  fun i k => h _ _ (hr.comp (Fin.strictMono_succAbove i)) (hc.comp (Fin.strictMono_succAbove k))

private theorem reorder_zero {f g c : Fin n → ℤ} (h : ∀ i, ∃ j, g j = f i)
    (hd : (A.submatrix g c).det = 0) : (A.submatrix f c).det = 0 := by
  choose σ hσ using h
  by_cases hi : Function.Injective σ
  · let e : Equiv.Perm (Fin n) := Equiv.ofBijective σ
      ((Fintype.bijective_iff_injective_and_card σ).mpr ⟨hi, rfl⟩)
    have he : A.submatrix f c = (A.submatrix g c).submatrix e id := by
      ext i j
      exact congrArg (fun t => A t (c j)) (hσ i).symm
    rw [he, det_permute, hd, mul_zero]
  · unfold Function.Injective at hi
    push Not at hi
    obtain ⟨i,j,hij,hn⟩ := hi
    apply det_zero_of_row_eq hn
    funext k
    simp [← hσ i, ← hσ j, hij]

def firstVec (B : Matrix (Fin (n+1)) (Fin (n+1)) ℚ) :=
  normal (B.submatrix Fin.succ id)

theorem firstVec_eq (B : Matrix (Fin (n+1)) (Fin (n+1)) ℚ) (k : Fin (n+1)) :
    firstVec B k = B.adjugate k 0 := by
  simp [firstVec, normal, adjugate_fin_succ_eq_det_submatrix, submatrix_submatrix]

theorem firstVec_rest (B : Matrix (Fin (n+1)) (Fin (n+1)) ℚ) (i : Fin (n+1))
    (hi : i ≠ 0) : B i ⬝ᵥ firstVec B = 0 := by
  obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
  rw [Fin.succAbove_zero]
  exact normal_zero (B.submatrix Fin.succ id) j

theorem inside {r c : Fin (n+2) → ℤ} (hr : StrictMono r) (hc : StrictMono c)
    (h : MinorOK A (n+1)) (hs : SpanOK A (n+1) (r (Fin.last (n+1)) - r 0))
    (hb : (A.submatrix r c).det < 0) (y : ℤ)
    (hy : r 0 < y) (hy' : y < r (Fin.last (n+1))) :
    (fun k => A y (c k)) ⬝ᵥ firstVec (A.submatrix r c) = 0 := by
  let B := A.submatrix r c
  let l := Fin.last (n+1)
  by_cases sel : ∃ i, r i = y
  · obtain ⟨i, rfl⟩ := sel
    exact firstVec_rest B i (by intro e; rw [e] at hy; exact lt_irrefl _ hy)
  let mid := fun i : Fin n => r i.succ.castSucc
  let s := insert y (univ.image mid)
  have cs : s.card = n+1 := by
    have hn : y ∉ univ.image mid := by
      intro hyi
      obtain ⟨i,_,hi⟩ := mem_image.mp hyi
      exact sel ⟨i.succ.castSucc, hi⟩
    have hm : Function.Injective mid :=
      (hr.comp (Fin.strictMono_castSucc.comp Fin.strictMono_succ)).injective
    simp [s, card_insert_of_notMem hn, card_image_of_injective _ hm]
  let u : Fin (n+1) → ℤ := s.orderEmbOfFin cs
  have hu : StrictMono u := (s.orderEmbOfFin cs).strictMono
  have range_u (x : ℤ) : (∃ i, u i = x) ↔ x ∈ s := by
    change x ∈ Set.range ⇑(s.orderEmbOfFin cs) ↔ _
    rw [range_orderEmbOfFin]
    rfl
  have bounds (i) : r 0 < u i ∧ u i < r l := by
    have hi := (range_u _).mp ⟨i, rfl⟩
    rcases mem_insert.mp hi with e | e
    · rw [e]; exact ⟨hy, hy'⟩
    obtain ⟨t,_,ht⟩ := mem_image.mp e
    rw [← ht]
    exact ⟨hr (show 0 < t.succ.castSucc from Nat.zero_lt_succ t.val), hr (Fin.castSucc_lt_last _)⟩
  have mid_u (i : Fin n) : ∃ j, u j = r i.succ.castSucc :=
    (range_u _).mpr (mem_insert_of_mem (mem_image_of_mem mid (mem_univ i)))
  let a := Fin.cons (α := fun _ => ℤ) (r 0) u
  let b := Fin.snoc (α := fun _ => ℤ) u (r l)
  have ha : StrictMono a := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [a] using (bounds 0).1
    · simpa [a, ← Fin.succ_castSucc] using hu (show j.castSucc < j.succ from Fin.castSucc_lt_succ)
  have hb' : StrictMono b := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [b, l] using (bounds (Fin.last n)).2
    · simpa only [b, Fin.succ_castSucc, Fin.snoc_castSucc] using hu (show j.castSucc < j.succ from Fin.castSucc_lt_succ)
  let V := A.submatrix u c
  have hV : Alt (normal V) := by
    apply alt_normal
    exact fun k => h u _ hu (hc.comp (Fin.strictMono_succAbove k))
  have ea : (-1 : ℚ) ^ (0 : Fin (n+2)).val * (B *ᵥ normal V) 0 =
      (A.submatrix a c).det := by
    have hd := dot_normal (A.submatrix a c) 0
    have he : (A.submatrix a c).submatrix (0 : Fin (n+2)).succAbove id = V := by
      ext i j; simp [V, a]
    have h0 : (A.submatrix a c) 0 = B 0 := by funext j; simp [B, a]
    rw [he, h0] at hd
    exact hd
  have eb : (-1 : ℚ)^l.val * (B *ᵥ normal V) l = (A.submatrix b c).det := by
    have hd := dot_normal (A.submatrix b c) l
    have he : (A.submatrix b c).submatrix l.succAbove id = V := by
      ext i j; simp [V, b, l]
    have hl : (A.submatrix b c) l = B l := by funext j; simp [B, b, l]
    rw [he, hl] at hd
    exact hd
  have hw : Alt (B *ᵥ normal V) := by
    intro k
    refine Fin.cases ?_ (fun t => ?_) k
    · rw [ea]
      apply hs a c ha hc
      simpa [a] using (bounds (Fin.last n)).2
    refine Fin.lastCases ?_ (fun i => ?_) t
    · rw [Fin.succ_last, eb]
      apply hs b c hb' hc
      simpa [b, l] using (bounds 0).1
    obtain ⟨j,hj⟩ := mid_u i
    have e : B i.castSucc.succ = V j := by
      funext k; simp [B, V, hj]
    change 0 ≤ _ * (B i.castSucc.succ ⬝ᵥ normal V)
    rw [e, normal_zero, mul_zero]
  rw [no_alt hb (good_faces hr hc h) hV hw, mulVec_zero, Pi.zero_apply, mul_zero] at eb
  let f := Fin.cons (α := fun _ => ℤ) y (fun k : Fin (n+1) => r k.succ)
  have hf (i) : ∃ j, b j = f i := by
    refine Fin.cases ?_ (fun t => ?_) i
    · obtain ⟨j,hj⟩ := (range_u y).mpr (mem_insert_self _ _)
      exact ⟨j.castSucc, by simp [b, f, hj]⟩
    refine Fin.lastCases ?_ (fun k => ?_) t
    · exact ⟨l, by simp [b, f, l]⟩
    obtain ⟨j,hj⟩ := mid_u k
    exact ⟨j.castSucc, by simp [b, f, hj]⟩
  have hd := dot_normal (A.submatrix f c) 0
  have he : (A.submatrix f c).submatrix (0 : Fin (n+2)).succAbove id =
      B.submatrix Fin.succ id := by ext i j; simp [B, f]
  have h0 : (A.submatrix f c) 0 = (fun k => A y (c k)) := by funext k; simp [f]
  rw [he, h0, reorder_zero hf eb.symm] at hd
  simpa [firstVec, B] using hd

#print axioms inside
end LaceWindow
