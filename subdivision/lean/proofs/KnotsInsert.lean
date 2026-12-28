import KnotsBlend

noncomputable section
namespace Spline.Knots
open Multiset
variable {R : Type*} [Field R] [LinearOrder R]

omit [Field R] in
theorem mem_bounds {g : ℤ → R} (hg : Monotone g) (j : ℤ) (k : ℕ) {x : R}
    (hx : x ∈ window g j (k+1)) : g j ≤ x ∧ x ≤ g (j+k) := by
  induction k generalizing j with
  | zero =>
    simp [window] at hx
    simp [hx]
  | succ k ih =>
    rw [window, mem_cons] at hx
    rcases hx with rfl | h
    · exact ⟨le_rfl, hg (by omega)⟩
    obtain ⟨ha,hb⟩ := ih (j+1) h
    exact ⟨(hg (by omega)).trans ha, hb.trans (hg (by omega))⟩

theorem basis_eq (J : R → ℕ → R) {g t : ℤ → R} (hg : Monotone g) (ht : Monotone t)
    {j i : ℤ} {n : ℕ} (h : window g j (n+2) = window t i (n+2)) :
    basis J g n j = basis J t n i := by
  have ends (f : ℤ → R) (l : ℤ) : f l ∈ window f l (n+2) ∧
      f (l+↑(n+1)) ∈ window f l (n+2) := by
    constructor
    · rw [window]; exact mem_cons_self _ _
    · rw [snoc]; exact mem_cons_self _ _
  have e₁ := ends g j
  have e₂ := ends t i
  rw [h] at e₁
  rw [← h] at e₂
  have ha := le_antisymm (mem_bounds hg _ _ e₂.1).1 (mem_bounds ht _ _ e₁.1).1
  have hb := le_antisymm (mem_bounds ht _ _ e₁.2).2 (mem_bounds hg _ _ e₂.2).2
  simp only [Nat.cast_add, Nat.cast_one, ← add_assoc] at hb
  rw [basis, basis, h, ha, hb]

/-- The two entries of the actual insertion matrix transform all jet data.
The enlarged grid g may have ties, including across the insertion index p. -/
theorem insert_basis (J : R → ℕ → R) (g : ℤ → R) (hg : Monotone g) (p j : ℤ) (n : ℕ) :
    basis J (drop g p) n j =
    L (drop g p) n (g p) j * basis J g n j + D (drop g p) n (g p) j * basis J g n (j+1) := by
  rcases le_or_gt (g p) (drop g p j) with ha | ha
  · simp only [L, D, left, right, if_pos ha, zero_mul, one_mul, zero_add]
    exact basis_eq J (drop_mono g p hg) hg (copies g p j (n+1) hg ha)
  rcases le_or_gt (drop g p (j+n+1)) (g p) with hb | hb
  · simp only [L, D, left, right, if_neg ha.not_ge, if_pos hb, zero_mul, one_mul, add_zero]
    exact basis_eq J (drop_mono g p hg) hg (stays g p j (n+1) hg (by
      rw [Nat.cast_add, Nat.cast_one, ← add_assoc]; exact hb))
  exact interior J g hg p j n ha hb

/-- Jets of the truncated power at nodes off y. -/
def jet (n : ℕ) (y x : R) (k : ℕ) :=
  if y < x then (n.choose k : R) * (x-y)^(n-k) else 0

def spline (g : ℤ → R) (n : ℕ) (j : ℤ) (y : R) := basis (jet n y) g n j

theorem insert_spline (g : ℤ → R) (hg : Monotone g) (p j : ℤ) (n : ℕ) (y : R) :
    spline (drop g p) n j y =
    step (drop g p) n (g p) j j * spline g n j y +
    step (drop g p) n (g p) (j+1) j * spline g n (j+1) y := by
  simpa [spline, step] using insert_basis (jet n y) g hg p j n

#print axioms insert_basis
#print axioms insert_spline
end Spline.Knots
