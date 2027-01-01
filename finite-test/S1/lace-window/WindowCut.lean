import WindowSpan

/-! A separator between the first and last rows rules out a shortest negative
minor. The overlap only needs to determine the coordinates of a functional
that vanishes on the rows strictly between the two endpoints. -/

noncomputable section
namespace LaceWindow
open Matrix
variable {A : Matrix ℤ ℤ ℚ} {x y : ℤ}

structure Cut (A : Matrix ℤ ℤ ℚ) (x y : ℤ) (d : ℕ) where
  lo : ℤ
  hi : ℤ
  left : ∀ j, hi < j → A x j = 0
  right : ∀ j, j < lo → A y j = 0
  sides : ∀ i, (∀ j, hi < j → A i j = 0) ∨ (∀ j, j < lo → A i j = 0)
  full : ∀ {m : ℕ}, m ≤ d → ∀ (c : Fin m → ℤ) (_ : StrictMono c) (z : Fin m → ℚ),
    (∀ i, x < i → i < y → (fun k => A i (c k)) ⬝ᵥ z = 0) →
    ∀ k, lo ≤ c k → c k ≤ hi → z k = 0

theorem cut_excludes {n d : ℕ} (hd : n+2 ≤ d) {r c : Fin (n+2) → ℤ} (hr : StrictMono r) (hc : StrictMono c)
    (h : MinorOK A (n+1)) (h' : MinorOK A n)
    (hs : SpanOK A (n+1) (r (Fin.last (n+1)) - r 0))
    (sep : Cut A (r 0) (r (Fin.last (n+1))) d) : 0 ≤ (A.submatrix r c).det := by
  by_contra! hb
  let B := A.submatrix r c
  let z := firstVec B
  let l := Fin.last (n+1)
  have nz : z l ≠ 0 := by
    rw [show z l = B.adjugate l 0 from firstVec_eq B l]
    exact corner hb (good_faces hr hc h) (fun _ _ ha hd => h' _ _ (hr.comp ha) (hc.comp hd))
  have hl : sep.lo ≤ c l := by
    by_contra! ht
    exact hb.ne (det_eq_zero_of_row_eq_zero l
      (fun j => sep.right _ (lt_of_le_of_lt (hc.monotone (Fin.le_last j)) ht)))
  have hv := sep.full hd c hc z (inside hr hc h hs hb)
  let w := fun k => if sep.lo ≤ c k then z k else 0
  have hw : B *ᵥ w = 0 := by
    funext i
    by_cases H : ∀ j, sep.hi < j → A (r i) j = 0
    · change ∑ k, B i k * w k = 0
      apply Finset.sum_eq_zero
      intro k _
      change A (r i) (c k) * (if sep.lo ≤ c k then z k else 0) = 0
      split_ifs with hk
      · rcases le_or_gt (c k) sep.hi with hle | hgt
        · rw [hv k hk hle, mul_zero]
        · rw [H _ hgt, zero_mul]
      · rw [mul_zero]
    have hi : i ≠ 0 := by intro e; subst i; exact H sep.left
    have hh := (sep.sides (r i)).resolve_left H
    change B i ⬝ᵥ w = 0
    rw [← firstVec_rest B i hi]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : sep.lo ≤ c k
    · simp [w, hk, z]
    · simp [w, hk, B, hh _ (lt_of_not_ge hk)]
  have he := congrArg (fun v => (B.adjugate *ᵥ v) l) hw
  simp only [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, Pi.smul_apply,
    smul_eq_mul, mulVec_zero, Pi.zero_apply] at he
  have e := (mul_eq_zero.mp he).resolve_left hb.ne
  exact nz (by simpa only [w, if_pos hl] using e)

def Through {I J : Type} [LinearOrder I] [LinearOrder J] (d : ℕ) (M : Matrix I J ℚ) : Prop :=
  ∀ m, m ≤ d → ∀ (r : Fin m → I) (c : Fin m → J), StrictMono r → StrictMono c →
    0 ≤ (M.submatrix r c).det

/-- Local rectangles can be glued when every pair of rows outside a common
rectangle admits a cut for selections of at most k columns. -/
theorem local_to_global {k : ℕ}
    (cover : ∀ x y : ℤ, x ≤ y →
      Nonempty (Cut A x y k) ∨
      ∀ (m : ℕ), m+1 ≤ k → ∀ (r c : Fin (m+1) → ℤ), StrictMono r → StrictMono c →
        r 0 = x → r (Fin.last m) = y → 0 ≤ (A.submatrix r c).det)
    (single : ∀ i j, 0 ≤ A i j) : Through k A := by
  suffices ∀ n, n ≤ k → MinorOK A n from this
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hnk
    match n with
    | 0 => intro r c _ _; simp
    | 1 => intro r c _ _; rw [det_fin_one]; exact single _ _
    | m+2 =>
      have aux (d : ℕ) : SpanOK A (m+1) d := by
        induction d with
        | zero =>
          intro r c hr _ hd
          have h := hr.monotone (Fin.zero_le (Fin.last (m+1)))
          omega
        | succ d prev =>
          intro r c hr hc hd
          have h := hr.monotone (Fin.zero_le (Fin.last (m+1)))
          rcases cover _ _ h with sep | done
          · obtain ⟨sep⟩ := sep
            apply cut_excludes hnk hr hc (ih _ (by omega) (by omega)) (ih _ (by omega) (by omega)) _ sep
            intro t u ht hu htu
            exact prev t u ht hu (by omega)
          · exact done _ hnk _ _ hr hc rfl rfl
      intro r c hr hc
      exact aux ((r (Fin.last (m+1)) - r 0).toNat+1) r c hr hc (by omega)

#print axioms local_to_global
end LaceWindow
