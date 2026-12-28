import KnotsGrid

noncomputable section
namespace Spline.Knots
open Matrix Finset
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

omit [Field R] [LinearOrder R] [IsStrictOrderedRing R] in
theorem window_eq {g t : ℤ → R} (j : ℤ) (k : ℕ) (h : ∀ i, j ≤ i → i < j+k → g i = t i) :
    window g j k = window t j k := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    rw [window, window, h j le_rfl (by omega), ih _ (fun i hi hj => h i (by omega) (by omega))]

omit [IsStrictOrderedRing R] in
theorem shift_tn (J : ℤ → R → ℕ → R) {g : ℤ → R} {n : ℕ} (ht : TN (data J g n)) (s : ℤ) :
    TN (data J (fun i => g (i+s)) n) := by
  have hw (j : ℤ) (k : ℕ) : window (fun i => g (i+s)) j k = window g (j+s) k := by
    induction k generalizing j with
    | zero => rfl
    | succ k ih => rw [window, window, ih, show j+1+s = j+s+1 by omega]
  have he : data J (fun i => g (i+s)) n = (data J g n).submatrix (fun i => i+s) id := by
    ext i j
    simp only [data, basis, submatrix_apply, id_eq, hw, show i+n+1+s = i+s+n+1 by omega]
  rw [he]
  exact ht.select (fun _ _ h => by omega) strictMono_id

theorem tn_subgrid (J : ℤ → R → ℕ → R) {g : ℤ → R} {n : ℕ} (hg : Monotone g)
    (ht : TN (data J g n)) {t : ℤ → ℤ} (hs : StrictMono t) : TN (data J (g ∘ t) n) := by
  intro k r c hr hc
  let a : ℤ := -((univ.sup (fun i => (-r i).toNat) : ℕ) : ℤ)
  let b : ℤ := (univ.sup (fun i => (r i).toNat) : ℕ) + (n : ℤ) + 1
  let s := t a - a
  obtain ⟨u,hu,he⟩ := approx J n a b (g := fun i => g (i+s))
    (fun _ _ h => hg (add_le_add_left h _)) (shift_tn J ht s) (fun i => t i - s)
    (fun _ _ h => sub_lt_sub_right (hs h) _) (by dsimp [s]; omega)
  simp only [sub_add_cancel] at he
  have eq : (data J (g ∘ t) n).submatrix r c = (data J u n).submatrix r c := by
    ext i j
    have ha : a ≤ r i := by
      have := le_sup (f := fun i => (-r i).toNat) (mem_univ i)
      dsimp only at this
      unfold a; omega
    have hb : r i+n+1 ≤ b := by
      have := le_sup (f := fun i => (r i).toNat) (mem_univ i)
      dsimp only at this
      unfold b; omega
    have hw := window_eq (g := u) (t := g ∘ t) (r i) (n+2)
      (fun x hx hy => he x (by omega) (by omega))
    simp only [submatrix_apply, data, basis, hw, he _ ha (by omega), he _ (by omega) hb,
      Function.comp_apply]
  rw [eq]
  exact hu _ _ _ hr hc

#print axioms tn_subgrid
end Spline.Knots
