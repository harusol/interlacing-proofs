import FiveBend

namespace Five
open Matrix Spline

def panelMatrix (a r c : Row) : Matrix (Fin 5) (Fin 3) ℚ :=
  Matrix.of fun i => (panel a r c i).vec

theorem pair_of_step {a r : Row} (h1 : Pos r)
    (hx : r.a ≤ a.a) (hy : a.b ≤ r.b) (hz : a.z ≤ r.z) (hm : a.b*r.z ≤ a.z*r.b) :
    Pair a r :=
  ⟨(mul_le_mul hz hx h1.1.le h1.2.1.le).trans_eq (mul_comm _ _),
    (mul_le_mul hy hx h1.1.le h1.2.2.le).trans_eq (mul_comm _ _), hm⟩

theorem panel_tn (a r c : Row) (h0 : Pos a) (h1 : Pos r) (h2 : Pos c)
    (h01 : Pair a r) (h12 : Pair r c) (he : c.a = c.b)
    (ha : a.mass = c.mass) (hr : r.mass = c.mass)
    (p q v t : ℚ)
    (ha1 : a.a-r.a = p) (hb1 : r.b-a.b = q)
    (ha2 : r.a-c.a = v) (hb2 : c.b-r.b = t)
    (hq : 0 ≤ q) (hp : q ≤ p) (ht : 0 ≤ t) (hv : t ≤ v)
    (bend : q*v ≤ p*t) :
    TN (panelMatrix a r c) := by
  have hf : c.flip = c := by
    cases c
    simp only [Row.flip, Row.mk.injEq]
    exact ⟨he.symm, trivial, he⟩
  have mass (i) : (panel a r c i).mass = c.mass := by
    fin_cases i <;> simp [panel,Row.mass,Row.flip] at * <;> linarith only [ha, hr]
  have hpos : 0 ≤ c.mass := by
    unfold Row.mass
    linarith only [h2.1, h2.2.1, h2.2.2]
  have turns : ∀ i j k, i < j → j < k →
      0 ≤ turn (panel a r c i) (panel a r c j) (panel a r c j) (panel a r c k) := by
    have hp0 := hq.trans hp
    have hv0 := ht.trans hv
    have h3 : q*t ≤ p*v := mul_le_mul hp hv ht hp0
    have h4 : q*q ≤ p*p := mul_le_mul hp hp hq hp0
    have h5 : t*t ≤ v*v := mul_le_mul hv hv ht hv0
    have hv' : r.a-c.b = v := he ▸ ha2
    have ht' : c.a-r.b = t := he.symm ▸ hb2
    apply all_turns
    all_goals
      simp only [turn,Row.flip,ha1,hb1,ha2,hb2,hv',ht']
      linarith only [h3,h4,h5,bend]
  apply tn_of_rows
  · intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h1.flip
    · exact h0.flip
  · exact all_pairs h0 h1 h2 h01 h12 hf
  · intro i j k hij hjk
    rw [det_of_turn (mass i) (mass j) (mass k)]
    exact mul_nonneg hpos (turns i j k hij hjk)

theorem scale_rows {M : Matrix (Fin 5) (Fin 3) ℚ} (h : TN M) (w : Fin 5 → ℚ)
    (hw : ∀ i, 0 ≤ w i) : TN (Matrix.of fun i j => w i * M i j) := by
  intro n r c hr hc
  change 0 ≤ (Matrix.of fun i j : Fin n => w (r i) * (M.submatrix r c) i j).det
  rw [Matrix.det_mul_column (fun i => w (r i)) (M.submatrix r c)]
  exact mul_nonneg (Finset.prod_nonneg fun _ _ => hw _) (h n r c hr hc)

end Five
