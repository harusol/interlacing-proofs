import WindowSolid
import WindowFaces

/-! The column-contiguous test for the Lace matrix. No extra rank
hypothesis on the input counts or on the finite window is required. -/

noncomputable section
namespace LaceWindow
open Matrix Polynomial Spline
variable {n : ℕ} {P : ℕ → ℕ → ℚ[X]} {F : ℕ → List ℤ}

/-- The top n rows already distinguish every linear combination of columns.
Extend the functional to polynomials and adjust its constant coordinate. -/
theorem window_independent (h : Data n P) : IndependentCols (window P n) := by
  intro k c hc z hz
  let f := fun i => ((c i).val : ℤ)+1
  have hf : StrictMono f := by
    intro i j hij
    have := hc hij
    dsimp [f]; omega
  let L := pairing f z 0
  let M := L - L (P n 0) • lcoeff ℚ 0
  have hh (j) (hj : j ≤ n) : M (P n j) = 0 := by
    have const := (h.edges n le_rfl j hj).2.1
    simp only [M,L,LinearMap.sub_apply,LinearMap.smul_apply,lcoeff_apply,smul_eq_mul,const]
    by_cases h0 : j = 0
    · simp [h0]
    rw [if_neg h0,mul_zero,sub_zero]
    let i : Fin (2*n) := ⟨j-1,by omega⟩
    let t : Fin (n+1) := ⟨j,by omega⟩
    have e : (i.val : ℤ)+1 = block 0 t := by simp only [i,t,block]; omega
    have he := hz i
    simp only [window,submatrix_apply,e,Lace_block,rows] at he
    exact he
  funext i
  have hk : 0 ≤ f i := by dsimp [f]; omega
  have hu : (f i-0).toNat ≤ n := by dsimp [f]; omega
  have hp : 0 ≠ (f i-0).toNat := by dsimp [f]; omega
  have he := h.basis n le_rfl M hh _ hu
  have pow := pairing_pow hf z 0 i hk
  rw [sub_zero] at pow hp
  simpa [M,L,coeff_X_pow,hp,pow] using he

/-- Through each prescribed order, only consecutive columns need testing. -/
theorem column_through (h : Data n P) (hn : 0 < n) (d : ℕ) :
    Through d (Lace (rows P n)) ↔ ColumnTest d (window P n) :=
  (through_iff h hn d).trans (column_test_iff (window_independent h) d)

/-- A finite set of tests, with an explicit bound on the order. -/
theorem column_criterion (h : Data n P) (hn : 0 < n) :
    TN (Lace (rows P n)) ↔ ColumnTest n (window P n) := by
  rw [criterion h hn, ← column_test_iff (window_independent h)]
  constructor
  · exact fun ht m _ => ht m
  intro ht m r c hr hc
  have hm : m ≤ n := by simpa using Fintype.card_le_of_injective c hc.injective
  exact ht m hm r c hr hc

theorem face_column_through (h : FaceData n F) (hn : 0 < n) (d : ℕ) :
    Through d (Lace (rows (images F) n)) ↔ ColumnTest d (window (images F) n) :=
  column_through h.data hn d

theorem face_column_criterion (h : FaceData n F) (hn : 0 < n) :
    TN (Lace (rows (images F) n)) ↔ ColumnTest n (window (images F) n) :=
  column_criterion h.data hn

#print axioms window_independent
#print axioms column_through
#print axioms column_criterion
#print axioms face_column_through
#print axioms face_column_criterion
end LaceWindow
