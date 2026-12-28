import StripSpread

namespace Strip
open Matrix Finset Spline

/-- Label each pair of joined rows by its first index; leave other indices alone. -/
private def tag (i : ℤ) := if i % 5 = 0 then i - 1 else i

private theorem tag_mono : Monotone tag := by
  intro i j hij
  unfold tag
  split <;> split <;> omega

private def glue (d : ℚ) : Matrix ℤ ℤ ℚ := fun i j =>
  if tag i = tag j then
    if i = j then (if tag i % 5 = 4 then d else 1) else 1
  else 0

private theorem tag_pair {i j k : ℤ} (h : i < j) (hi : tag i = k) (hj : tag j = k) :
    i = k ∧ j = k+1 ∧ k % 5 = 4 := by
  unfold tag at hi hj
  split at hi <;> split at hj <;> omega

private theorem glue_tn {d : ℚ} (hd : 1 ≤ d) : TN (glue d) := by
  apply tn_of_blocks (A := glue d) tag_mono tag_mono (fun _ _ h => if_neg h)
  intro k n r c hr hc hrk hck
  match n with
  | 0 => simp
  | 1 =>
    rw [det_fin_one]
    have hd0 := le_trans zero_le_one hd
    simp only [submatrix_apply, glue, hrk, hck, ↓reduceIte]
    split_ifs <;> first | exact hd0 | exact zero_le_one
  | 2 =>
    obtain ⟨r₀, r₁, hk⟩ := tag_pair (hr (show 0 < 1 by decide)) (hrk 0) (hrk 1)
    obtain ⟨c₀, c₁, _⟩ := tag_pair (hc (show 0 < 1 by decide)) (hck 0) (hck 1)
    rw [det_fin_two]
    simp only [submatrix_apply, glue, hrk, hck, hk, ↓reduceIte]
    simp only [r₀, c₀, r₁, c₁, show k ≠ k+1 by omega, show k+1 ≠ k by omega, ↓reduceIte]
    exact sub_nonneg.mpr (mul_self_le_mul_self zero_le_one hd)
  | m+3 =>
    let a : Fin (m+3) := ⟨0, by omega⟩
    let b : Fin (m+3) := ⟨1, by omega⟩
    let e : Fin (m+3) := ⟨2, by omega⟩
    have h₁ := tag_pair (hr (show a < b from Nat.zero_lt_succ 0)) (hrk a) (hrk b)
    have h₂ := tag_pair (hr (show b < e from Nat.lt_succ_self 1)) (hrk b) (hrk e)
    omega

private theorem join_product (d : ℚ) (G : Matrix ℤ ℤ ℚ) :
    LocalProduct (glue d) G (join d G) := by
  intro i j
  refine ⟨{i-1, i, i+1}, ?_, ?_⟩
  · intro l hl
    simp only [mem_insert, mem_singleton] at hl
    have hne : tag i ≠ tag l := by
      unfold tag
      split <;> split <;> omega
    rw [glue, if_neg hne, zero_mul]
  · rw [sum_insert (by simp only [mem_insert, mem_singleton]; omega),
      sum_insert (by simp only [mem_singleton]; omega), sum_singleton]
    have left : tag i = tag (i-1) ↔ i % 5 = 0 := by
      unfold tag
      split <;> split <;> omega
    have right : tag i = tag (i+1) ↔ i % 5 = 4 := by
      unfold tag
      split <;> split <;> omega
    have diag : tag i % 5 = 4 ↔ i % 5 = 4 ∨ i % 5 = 0 := by
      unfold tag
      split <;> omega
    simp only [join, glue, left, right, diag, show i ≠ i-1 by omega, show i ≠ i+1 by omega,
      ↓reduceIte]
    split_ifs <;> first | omega | simp

theorem join_tn {G : Matrix ℤ ℤ ℚ} (h : TN G) {d : ℚ} (hd : 1 ≤ d) : TN (join d G) :=
  (glue_tn hd).localProduct h (join_product d G)

theorem global_tn (H : Matrix (Fin 5) (Fin 3) ℚ) (h : Spline.TN H) (d : ℚ) (hd : 1 ≤ d) :
    Spline.TN (join d (spread H)) :=
  join_tn (spread_tn h) hd

#print axioms global_tn
end Strip
