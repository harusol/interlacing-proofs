import StripBlocks

namespace Strip
open Matrix Finset Spline

/-- One copy of the rectangular matrix per integer, in block diagonal order. -/
def copies (H : Matrix (Fin 5) (Fin 3) ℚ) : Matrix ℤ ℤ ℚ := fun i j =>
  if i / 5 = j / 3 then H (slot 5 i) (slot 3 j) else 0

theorem copies_tn {H : Matrix (Fin 5) (Fin 3) ℚ} (h : TN H) : TN (copies H) := by
  apply tn_of_blocks (A := copies H) (f := fun i => i / 5) (g := fun j => j / 3)
    (fun _ _ hij => Int.ediv_le_ediv (by decide) hij)
    (fun _ _ hij => Int.ediv_le_ediv (by decide) hij)
    (fun _ _ hij => if_neg hij)
  intro k n r c hr hc hrk hck
  have he : (copies H).submatrix r c = H.submatrix (slot 5 ∘ r) (slot 3 ∘ c) := by
    ext i j
    exact if_pos ((hrk i).trans (hck j).symm)
  rw [he]
  apply h
  · intro i j hij
    have h₁ := hrk i
    have h₂ := hrk j
    have h₃ := hr hij
    change (r i % 5).toNat < (r j % 5).toNat
    omega
  · intro i j hij
    have h₁ := hck i
    have h₂ := hck j
    have h₃ := hc hij
    change (c i % 3).toNat < (c j % 3).toNat
    omega

/-- Shifted triples of rows, with a duplicate at every boundary. -/
def triples : Matrix ℤ ℤ ℚ := fun i j =>
  if (i % 3 = 0 ∧ j - i / 3 = 1) ∨ j - i / 3 = 2 ∨ (i % 3 = 2 ∧ j - i / 3 = 3)
    then 1 else 0

private theorem triples_cross {i i' j j' : ℤ} (hi : i' < i) (hj : j < j')
    (ha : triples i j ≠ 0) (hb : triples i' j' ≠ 0) : triples i = triples i' := by
  simp only [triples, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at ha hb
  funext k
  unfold triples
  congr 1
  apply propext
  omega

theorem triples_tn : TN triples := by
  intro n r c hr hc
  let A := triples.submatrix r c
  by_cases h : ∃ i i', i' < i ∧ A i = A i'
  · obtain ⟨i, i', hi, he⟩ := h
    exact (det_zero_of_row_eq (M := A) hi.ne' he).ge
  have ht : TN A := by
    apply TN.of_noncrossing
    · intro i j
      change 0 ≤ triples (r i) (c j)
      unfold triples
      split <;> simp
    · intro i i' j j' hj ha hb
      by_contra! hi
      have he := triples_cross (hr hi) (hc hj) ha hb
      exact h ⟨i, i', hi, funext fun k => congrFun he (c k)⟩
  exact ht n id id strictMono_id strictMono_id

theorem spread_product (H : Matrix (Fin 5) (Fin 3) ℚ) :
    LocalProduct (copies H) triples (spread H) := by
  intro i j
  let b := fun t : Fin 3 => block (i / 5) t
  have hinj : Function.Injective b :=
    Function.LeftInverse.injective (g := slot 3) (fun t => block_slot _ t)
  refine ⟨{b 0, b 1, b 2}, ?_, ?_⟩
  · intro l hl
    have hne : i / 5 ≠ l / 3 := by
      intro he
      have hel : b (slot 3 l) = l := by
        unfold b
        rw [he]
        exact block_eta 3 l
      apply hl
      rw [← hel]
      have ht : ∀ t : Fin 3, b t ∈ ({b 0, b 1, b 2} : Finset ℤ) := by
        simp only [mem_insert, mem_singleton, hinj.eq_iff]
        decide
      exact ht _
    rw [copies, if_neg hne, zero_mul]
  · have hdiv (t : Fin 3) : b t / 3 = i / 5 := block_div _ t
    have hmod (t : Fin 3) : b t % 3 = (t.val : ℤ) := by
      change (3 * (i / 5) + t.val) % 3 = _
      omega
    have he (t : Fin 3) : copies H i (b t) = H (slot 5 i) t := by
      rw [copies, hdiv, if_pos rfl, show slot 3 (b t) = t from block_slot _ _]
    rw [sum_insert (by simp [hinj.eq_iff]), sum_insert (by simp [hinj.eq_iff]), sum_singleton]
    simp only [he, triples, hdiv, hmod]
    by_cases h₁ : j - i / 5 = 1
    · simp [spread, h₁]
    by_cases h₂ : j - i / 5 = 2
    · simp [spread, h₂, add_assoc]
    by_cases h₃ : j - i / 5 = 3
    · simp [spread, h₃]
    simp [spread, h₁, h₂, h₃]

theorem spread_tn {H : Matrix (Fin 5) (Fin 3) ℚ} (h : TN H) : TN (spread H) :=
  (copies_tn h).localProduct triples_tn (spread_product H)

end Strip
