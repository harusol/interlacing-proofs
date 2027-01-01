import WindowCut
import WindowBasis

/-! An exact 2n-by-n test for the doubly infinite Lace matrix. -/
noncomputable section
namespace LaceWindow
open Matrix Polynomial Spline
variable {n : ℕ} {P : ℕ → ℕ → ℚ[X]}

def rows (P : ℕ → ℕ → ℚ[X]) (n : ℕ) (j : Fin (n+1)) := P n j.val

def window (P : ℕ → ℕ → ℚ[X]) (n : ℕ) : Matrix (Fin (2*n)) (Fin n) ℚ :=
  (Lace (rows P n)).submatrix (fun i => (i.val : ℤ) + 1) (fun j => (j.val : ℤ) + 1)

private theorem left_support (h : Data n P) (u x k : ℤ)
    (hx : x < ((n : ℤ)+1)*u + n) (hk : u + n ≤ k) :
    Lace (rows P n) x k = 0 := by
  let v := x / (↑(n+1 : ℕ) : ℤ)
  let j := slot (n+1) x
  have e : (((n : ℤ)+1) * v + j.val) = x := by
    simpa only [block, Nat.cast_add, Nat.cast_one] using block_eta (n+1) x
  have hj : j.val ≤ n := Nat.le_of_lt_succ j.isLt
  have hv : v ≤ u := by
    by_contra! gt
    have hh := mul_le_mul_of_nonneg_left (show u+1 ≤ v by omega)
      (show (0:ℤ) ≤ n+1 by omega)
    rw [mul_add, mul_one] at hh
    omega
  have he : block v j = x := block_eta (n+1) x
  rw [← he, Lace_block, coeffZ, if_neg (by omega)]
  obtain ⟨hd,_,ht⟩ := h.edges n le_rfl j.val hj
  change (P n j.val).coeff _ = 0
  rcases eq_or_lt_of_le (show n ≤ (k-v).toNat by omega) with eq | gt
  · have hv' : v = u := by omega
    rw [hv'] at e
    rw [← eq, ht, if_neg (by omega)]
  · exact coeff_eq_zero_of_natDegree_lt (by omega)

private theorem right_support (h : Data n P) (u x k : ℤ)
    (hx : ((n : ℤ)+1)*u < x) (hk : k ≤ u) :
    Lace (rows P n) x k = 0 := by
  let v := x / (↑(n+1 : ℕ) : ℤ)
  let j := slot (n+1) x
  have e : (((n : ℤ)+1) * v + j.val) = x := by
    simpa only [block, Nat.cast_add, Nat.cast_one] using block_eta (n+1) x
  have hj : j.val ≤ n := Nat.le_of_lt_succ j.isLt
  have hv : u ≤ v := by
    by_contra! gt
    have hh := mul_le_mul_of_nonneg_left (show v+1 ≤ u by omega)
      (show (0:ℤ) ≤ n+1 by omega)
    rw [mul_add, mul_one] at hh
    omega
  have he : block v j = x := block_eta (n+1) x
  rw [← he, Lace_block, coeffZ]
  split
  · rfl
  · have hv' : v = u := by omega
    rw [hv'] at e
    obtain ⟨_,hc,_⟩ := h.edges n le_rfl j.val hj
    change (P n j.val).coeff _ = 0
    rw [show (k-v).toNat = 0 by omega, hc, if_neg (by omega)]

private def separator {d : ℕ} (h : Data n P) (hn : 0 < n) (x y u : ℤ)
    (hx : x ≤ ((n : ℤ)+1)*u) (hy : ((n : ℤ)+1)*u+n ≤ y) :
    Cut (Lace (rows P n)) x y d where
  lo := u+1
  hi := u+n-1
  left j hj := left_support h u x j (by omega) (by omega)
  right j hj := right_support h u y j (by omega) (by omega)
  sides i := by
    by_cases e : i ≤ ((n : ℤ)+1)*u
    · exact Or.inl fun j hj => left_support h u i j (by omega) (by omega)
    · exact Or.inr fun j hj => right_support h u i j (by omega) (by omega)
  full := by
    intro m _ c hc z hz k hk hk'
    rw [← pairing_pow hc z u k (by omega)]
    apply h.interior _ _ _ (by omega) (by omega)
    intro j hj hj'
    let t : Fin (n+1) := ⟨j, by omega⟩
    have et : block u t = ((n : ℤ)+1)*u+j := by simp [block, t]
    have hh := hz (block u t) (by omega) (by omega)
    simp only [Lace_block, rows] at hh
    exact hh

private theorem translate (P : ℕ → ℕ → ℚ[X]) (n : ℕ) (x k t : ℤ) :
    Lace (rows P n) (x + ((n:ℤ)+1)*t) (k+t) = Lace (rows P n) x k := by
  have h : (↑(n+1 : ℕ) : ℤ) ≠ 0 := by omega
  rw [show (n:ℤ)+1 = ↑(n+1 : ℕ) by omega]
  unfold Lace slot
  simp only [Int.add_mul_emod_self_left, Int.add_mul_ediv_left _ _ h,
    add_sub_add_right_eq_sub]

theorem local_window {d : ℕ} (h : Data n P) (ht : Through d (window P n))
    (t : ℤ) (m : ℕ) (hd : m+1 ≤ d) (r c : Fin (m+1) → ℤ) (hr : StrictMono r) (hc : StrictMono c)
    (hx : ((n:ℤ)+1)*t < r 0)
    (hy : r (Fin.last m) ≤ ((n:ℤ)+1)*t + 2*n) :
    0 ≤ ((Lace (rows P n)).submatrix r c).det := by
  let a := ((n:ℤ)+1)*t
  have br (i : Fin (m+1)) : a < r i ∧ r i ≤ a+2*n :=
    ⟨hx.trans_le (hr.monotone (Fin.zero_le i)), (hr.monotone (Fin.le_last i)).trans hy⟩
  have bc : (∀ i, t < c i ∧ c i ≤ t+n) ∨
      ((Lace (rows P n)).submatrix r c).det = 0 := by
    by_cases e : ∀ i, t < c i ∧ c i ≤ t+n
    · exact Or.inl e
    right
    push Not at e
    obtain ⟨j,hj⟩ := e
    apply det_eq_zero_of_column_eq_zero j
    intro i
    have hb := br i
    by_cases hk : c j ≤ t
    · exact right_support h t (r i) (c j) hb.1 hk
    · apply left_support h (t+1) (r i) (c j)
      · rw [mul_add, mul_one]; unfold a at hb; omega
      · specialize hj (by omega); omega
  rcases bc with bc | he
  · let f : Fin (m+1) → Fin (2*n) := fun i =>
      ⟨(r i-a-1).toNat, by have := br i; omega⟩
    let g : Fin (m+1) → Fin n := fun i =>
      ⟨(c i-t-1).toNat, by have := bc i; omega⟩
    have hf : StrictMono f := by
      intro i j hij
      change (r i-a-1).toNat < (r j-a-1).toNat
      have := br i; have := hr hij; omega
    have hg : StrictMono g := by
      intro i j hij
      change (c i-t-1).toNat < (c j-t-1).toNat
      have := bc i; have := hc hij; omega
    have ee : (Lace (rows P n)).submatrix r c = (window P n).submatrix f g := by
      ext i j
      have hi : (↑(f i).val : ℤ) + 1 + a = r i := by have := br i; simp only [f]; omega
      have hj : (↑(g j).val : ℤ) + 1 + t = c j := by have := bc j; simp only [g]; omega
      simp only [window, submatrix_apply]
      rw [← hi, ← hj]
      exact translate _ _ _ _ t
    rw [ee]
    exact ht _ hd f g hf hg
  · exact he.ge

/-- The test preserves the first order at which a negative minor occurs. -/
theorem through_iff (h : Data n P) (hn : 0 < n) (d : ℕ) :
    Through d (Lace (rows P n)) ↔ Through d (window P n) := by
  constructor
  · intro ht m hm r c hr hc
    exact ht m hm (fun i => ((r i).val : ℤ)+1) (fun i => ((c i).val : ℤ)+1)
      (by intro i j hij; dsimp; have := hr hij; omega)
      (by intro i j hij; dsimp; have := hc hij; omega)
  by_cases hd : d = 0
  · intro _ m hm
    have : m = 0 := by omega
    subst m; intro r c _ _; simp
  intro ht
  have partition (x : ℤ) : ∃ t : ℤ, ((n:ℤ)+1)*t < x ∧ x ≤ ((n:ℤ)+1)*t+(n+1) := by
    refine ⟨(x-1)/((n:ℤ)+1), ?_⟩
    have hp : 0 < (n:ℤ)+1 := by omega
    have := Int.mul_ediv_add_emod (x-1) ((n:ℤ)+1)
    have := Int.emod_nonneg (x-1) hp.ne'
    have := Int.emod_lt_of_pos (x-1) hp
    omega
  apply local_to_global
  · intro x y _
    obtain ⟨t, hx, hx'⟩ := partition x
    by_cases hy : y ≤ ((n:ℤ)+1)*t+2*n
    · right
      intro m hm r c hr hc h0 hl
      exact local_window h ht t m hm r c hr hc (by omega) (by omega)
    · left
      exact ⟨separator h hn x y (t+1) (by rw [mul_add, mul_one]; omega)
        (by rw [mul_add, mul_one]; omega)⟩
  · intro i j
    obtain ⟨t, hi, hi'⟩ := partition i
    have he := local_window h ht t 0 (by omega) (fun _ => i) (fun _ => j)
      (by intro a b hab; omega) (by intro a b hab; omega) hi (by dsimp; omega)
    rw [det_fin_one] at he
    exact he

/-- Necessary and sufficient in every positive size. -/
theorem criterion (h : Data n P) (hn : 0 < n) :
    TN (Lace (rows P n)) ↔ TN (window P n) := by
  constructor
  · intro ht m
    exact (through_iff h hn m).mp (fun j _ => ht j) m le_rfl
  · intro ht m
    exact (through_iff h hn m).mpr (fun j _ => ht j) m le_rfl

#print axioms through_iff
#print axioms criterion
end LaceWindow
