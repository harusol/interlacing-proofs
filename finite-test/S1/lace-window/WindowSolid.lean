import WindowMix
import WindowCut

/-! Column-contiguous tests for a rectangular matrix of full column rank.
See Alseidi and Garloff, Theorem 2, applied to the transpose. We give a
rational argument using adjacent row additions in place of a limit. -/

noncomputable section
namespace LaceWindow
open Matrix Finset
variable {m n k : ℕ}

def Consecutive (c : Fin k → Fin n) : Prop :=
  ∀ i j y, c i < y → y < c j → ∃ t, c t = y

def ColumnTest (d : ℕ) (A : Matrix (Fin m) (Fin n) ℚ) : Prop :=
  ∀ k, k ≤ d → ∀ c : Fin k → Fin n, StrictMono c → Consecutive c → OnCols A c

private def width (c : Fin (k+1) → Fin n) := (c (Fin.last k)).val - (c 0).val

private structure Bad (r : Fin (k+2) → Fin m) (c : Fin (k+2) → Fin n)
    (A : Matrix (Fin m) (Fin n) ℚ) : Prop where
  prev : ∀ u : Fin (k+1) → Fin n, StrictMono u → OnCols A u
  short : ∀ u : Fin (k+2) → Fin n, StrictMono u → width u < width c → OnCols A u
  neg : (A.submatrix r c).det < 0

private theorem stable_bad {r : Fin (k+2) → Fin m} (hr : StrictMono r)
    (c : Fin (k+2) → Fin n) (A : Matrix (Fin m) (Fin n) ℚ) (h : Bad r c A)
    (a b : Fin m) (hab : Adj a b) :
    ∃ t : ℚ, 0 < t ∧ Bad r c (mix A a b t) := by
  obtain ⟨t,ht,hn⟩ := mix_negative hr h.neg a b
  exact ⟨t,ht,fun u hu => (h.prev u hu).mix hab ht,
    fun u hu hw => (h.short u hu hw).mix hab ht, hn⟩

private structure Interior (c : Fin (k+2) → Fin n) (u : Fin (k+1) → Fin n) : Prop where
  mono : StrictMono u
  bounds : ∀ i, c 0 < u i ∧ u i < c (Fin.last (k+1))
  includes : ∀ i : Fin k, ∃ j, u j = c i.succ.castSucc

private theorem fill_gap {c : Fin (k+2) → Fin n} (hc : StrictMono c)
    (gap : ¬Consecutive c) : ∃ u, Interior c u := by
  unfold Consecutive at gap
  push Not at gap
  obtain ⟨a,b,y,ha,hb,hy⟩ := gap
  let mid := fun i : Fin k => c i.succ.castSucc
  let s := insert y (univ.image mid)
  have cs : s.card = k+1 := by
    have hn : y ∉ univ.image mid := by
      intro h
      obtain ⟨i,_,hi⟩ := mem_image.mp h
      exact hy _ hi
    have hm : Function.Injective mid :=
      (hc.comp (Fin.strictMono_castSucc.comp Fin.strictMono_succ)).injective
    simp [s, card_insert_of_notMem hn, card_image_of_injective _ hm]
  refine ⟨s.orderEmbOfFin cs, (s.orderEmbOfFin cs).strictMono, ?_, ?_⟩
  · intro i
    rcases mem_insert.mp (s.orderEmbOfFin_mem cs i) with h | h
    · rw [h]
      exact ⟨(hc.monotone (Fin.zero_le a)).trans_lt ha, hb.trans_le (hc.monotone (Fin.le_last b))⟩
    obtain ⟨t,_,ht⟩ := mem_image.mp h
    rw [← ht]
    exact ⟨hc (show 0 < t.succ.castSucc from Nat.zero_lt_succ t.val), hc (Fin.castSucc_lt_last _)⟩
  · intro i
    change c i.succ.castSucc ∈ Set.range ⇑(s.orderEmbOfFin cs)
    rw [range_orderEmbOfFin]
    exact mem_insert_of_mem (mem_image_of_mem mid (mem_univ i))

/-- The transpose of a shortest bad selection forces a fixed smaller
minor to vanish, for every matrix with the same bad selection. -/
private theorem gap_zero {r : Fin (k+2) → Fin m} {c : Fin (k+2) → Fin n}
    (hr : StrictMono r) (hc : StrictMono c) {u : Fin (k+1) → Fin n}
    (hu : Interior c u) (A : Matrix (Fin m) (Fin n) ℚ) (h : Bad r c A) :
    (A.submatrix (r ∘ Fin.succ) u).det = 0 := by
  let l := Fin.last (k+1)
  let B := Aᵀ.submatrix c r
  let V := Aᵀ.submatrix u r
  have trans {d} (x : Fin d → Fin n) (y : Fin d → Fin m) :
      (Aᵀ.submatrix x y).det = (A.submatrix y x).det := by
    rw [← transpose_submatrix, det_transpose]
  have neg : B.det < 0 := (trans c r).trans_lt h.neg
  have hf : GoodFaces B := by
    intro i j
    unfold B; rw [submatrix_submatrix, trans]
    exact h.prev _ (hc.comp (Fin.strictMono_succAbove i)) _ (hr.comp (Fin.strictMono_succAbove j))
  have hv : Alt (normal V) := by
    apply alt_normal
    intro j
    simp only [V,submatrix_submatrix,Function.comp_id,trans]
    exact h.prev _ hu.mono _ (hr.comp (Fin.strictMono_succAbove j))
  let a := Fin.cons (α := fun _ => Fin n) (c 0) u
  let b := Fin.snoc (α := fun _ => Fin n) u (c l)
  have ha : StrictMono a := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [a] using (hu.bounds 0).1
    · simpa [a, ← Fin.succ_castSucc] using hu.mono
        (show j.castSucc < j.succ from Fin.castSucc_lt_succ)
  have hb : StrictMono b := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [b,l] using (hu.bounds (Fin.last k)).2
    · simpa only [b,Fin.succ_castSucc,Fin.snoc_castSucc] using hu.mono
        (show j.castSucc < j.succ from Fin.castSucc_lt_succ)
  have hw : Alt (B *ᵥ normal V) := by
    intro i
    refine Fin.cases ?_ (fun t => ?_) i
    · have hd := dot_normal (Aᵀ.submatrix a r) 0
      have he : (Aᵀ.submatrix a r).submatrix (0 : Fin (k+2)).succAbove id = V := by
        ext i j; simp [V,a]
      have h0 : (Aᵀ.submatrix a r) 0 = B 0 := by funext j; simp [B,a]
      rw [he,h0,trans] at hd
      refine le_trans (h.short a ha ?_ r hr) hd.ge
      have hl := hc (show (0 : Fin (k+2)) < Fin.last (k+1) from Nat.zero_lt_succ k)
      have hx := (hu.bounds (Fin.last k)).2
      simp [width,a]
      omega
    refine Fin.lastCases ?_ (fun j => ?_) t
    · rw [Fin.succ_last]
      have hd := dot_normal (Aᵀ.submatrix b r) l
      have he : (Aᵀ.submatrix b r).submatrix l.succAbove id = V := by
        ext i j; simp [V,b,l]
      have hl : (Aᵀ.submatrix b r) l = B l := by funext j; simp [B,b,l]
      rw [he,hl,trans] at hd
      refine le_trans (h.short b hb ?_ r hr) hd.ge
      have he' := hc (show (0 : Fin (k+2)) < Fin.last (k+1) from Nat.zero_lt_succ k)
      have hx := (hu.bounds 0).1
      simp [width,b,l]
      omega
    obtain ⟨p,hp⟩ := hu.includes j
    have e : B j.castSucc.succ = V p := by funext w; simp [B,V,hp]
    change 0 ≤ _ * (B j.castSucc.succ ⬝ᵥ normal V)
    rw [e,normal_zero,mul_zero]
  have he := congrFun (no_alt neg hf hv hw) 0
  simpa [normal,V,submatrix_submatrix,trans] using he


/-- When the columns are independent, the Alseidi–Garloff test for each
order can be iterated, retaining arbitrary row selections. -/
theorem column_test_iff {A : Matrix (Fin m) (Fin n) ℚ}
    (hi : IndependentCols A) (d : ℕ) : Through d A ↔ ColumnTest d A := by
  refine ⟨fun h j hj c hc _ r hr => h j hj r c hr hc, ?_⟩
  intro h
  suffices ∀ j, j ≤ d → ∀ c : Fin j → Fin n, StrictMono c → OnCols A c from
    fun j hj r c hr hc => this j hj c hc r hr
  intro j
  induction j with
  | zero => intro _ c _ r _; simp
  | succ j ih =>
    intro hj
    cases j with
    | zero =>
      intro c hc
      apply h _ hj c hc
      intro i j y h1 h2
      have : i = j := by omega
      subst i
      exact (h1.not_ge h2.le).elim
    | succ k =>
      have prev := ih (by omega)
      have aux (w : ℕ) : ∀ c : Fin (k+2) → Fin n, StrictMono c → width c < w → OnCols A c := by
        induction w with
        | zero => intro c _ hw; omega
        | succ w step =>
          intro c hc hw
          by_cases hg : Consecutive c
          · exact h _ hj _ hc hg
          intro r hr
          by_contra! hd
          have bad : Bad r c A :=
            ⟨prev,fun u hu hw' => step u hu (by omega),hd⟩
          obtain ⟨u,hu⟩ := fill_gap hc hg
          obtain ⟨s,hs,ne⟩ := hi.minor hu.mono
          exact ne (mix_propagate _ (stable_bad hr c) _ _ (hr.comp Fin.strictMono_succ)
            (gap_zero hr hc hu) s hs A bad)
      exact fun c hc => aux (width c + 1) c hc (Nat.lt_succ_self _)

#print axioms column_test_iff
end LaceWindow
