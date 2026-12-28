import LaceMinor
import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Linarith

noncomputable section
namespace Strong
open LaceMinor Polynomial

/-- Boundary counts by inclusion-exclusion over the m original facets.
The intersection of k distinct facets has m-k original vertices. -/
def boundary (F : ℕ → List ℤ) (m : ℕ) : List ℤ :=
  (List.range m).map fun i =>
    ∑ k ∈ Finset.range m, (-1 : ℤ)^k * (m.choose (k+1) : ℤ) *
      ((F (m-(k+1)))[i]?.getD 0)

theorem b2 : boundary faces 2 = [1, 2] := by decide
theorem b3 : boundary faces 3 = [1, 9, 9] := by decide
theorem b4 : boundary faces 4 = [1, 28, 78, 52] := by decide

def theta (m : ℕ) : ℤ[X] := h m - hPoly (m-1) (boundary faces m)

theorem theta2 : theta 2 = X := by
  norm_num [theta, h2, b2, hPoly, Finset.sum_range_succ]

theorem theta3 : theta 3 = 2*X + 2*X^2 := by
  norm_num [theta, h3, b3, hPoly, Finset.sum_range_succ]
  ring

theorem theta4 : theta 4 = X + 4*X^2 + X^3 := by
  norm_num [theta, h4, b4, hPoly, Finset.sum_range_succ]
  ring

theorem theta_nonneg (m : ℕ) (lo : 2 ≤ m) (hi : m ≤ 4) (i : ℕ) :
    0 ≤ (theta m).coeff i := by
  have : m = 2 ∨ m = 3 ∨ m = 4 := by omega
  rcases this with rfl | rfl | rfl
  · rw [theta2, coeff_X]; split <;> norm_num
  · have eq : theta 3 = C 2*X + C 2*X^2 := by rw [theta3]; norm_num
    rw [eq, coeff_add, coeff_C_mul, coeff_C_mul, coeff_X, coeff_X_pow]
    split_ifs <;> norm_num
  · have eq : theta 4 = X + C 4*X^2 + X^3 := by rw [theta4]; norm_num
    rw [eq, coeff_add, coeff_add, coeff_C_mul, coeff_X, coeff_X_pow, coeff_X_pow]
    split_ifs <;> norm_num

def overR (f : ℤ[X]) : ℝ[X] := f.map (Int.castRingHom ℝ)

def linear : List ℝ → ℝ[X]
  | [] => 1
  | a :: l => (X - C a) * linear l

theorem linear_ne (l : List ℝ) : linear l ≠ 0 := by
  induction l with
  | nil => exact one_ne_zero
  | cons a l ih => exact mul_ne_zero (X_sub_C_ne_zero a) ih

theorem linear_degree (l : List ℝ) : (linear l).natDegree = l.length := by
  induction l with
  | nil => simp [linear]
  | cons a l ih =>
    rw [linear, natDegree_mul (X_sub_C_ne_zero a) (linear_ne l),
      natDegree_X_sub_C, ih, List.length_cons, add_comm]

theorem linear_roots (l : List ℝ) : (linear l).roots = (l : Multiset ℝ) := by
  induction l with
  | nil => simp [linear]
  | cons a l ih =>
    rw [linear, roots_mul (mul_ne_zero (X_sub_C_ne_zero a) (linear_ne l)),
      roots_X_sub_C, ih]
    rfl

/-- The list accounts for the full degree, including multiplicities. -/
structure ExactRoots (f : ℤ[X]) (l : List ℝ) : Prop where
  ne : overR f ≠ 0
  degree : f.natDegree = l.length
  roots : (overR f).roots = (l : Multiset ℝ)

theorem ExactRoots.of_factor {f : ℤ[X]} {l : List ℝ} (c : ℝ) (hc : c ≠ 0)
    (eq : overR f = C c * linear l) : ExactRoots f l := by
  constructor
  · rw [eq]
    exact mul_ne_zero (C_ne_zero.mpr hc) (linear_ne l)
  · have inj : Function.Injective (Int.castRingHom ℝ) := Int.cast_injective
    rw [← natDegree_map_eq_of_injective inj]
    change (overR f).natDegree = _
    rw [eq, natDegree_C_mul hc, linear_degree]
  · rw [eq, roots_C_mul _ hc, linear_roots]

theorem ExactRoots.iff_eval {f : ℤ[X]} {l : List ℝ} (e : ExactRoots f l) (x : ℝ) :
    (overR f).eval x = 0 ↔ x ∈ l := by
  change (overR f).IsRoot x ↔ _
  rw [← mem_roots e.ne, e.roots]
  simp

def leftT : ℝ := -2 - √3
def rightT : ℝ := -2 + √3
def leftH : ℝ := (-9 - √69)/6
def rightH : ℝ := (-9 + √69)/6

theorem factor_pair (r s b c : ℝ) (hs : -(r+s) = b) (hp : r*s = c) :
    (X - C r)*(X - C s) = X^2 + C b * X + C c := by
  rw [← hs, ← hp, map_neg, map_add, map_mul]
  ring

theorem factorT : (X - C leftT)*(X - C rightT) = X^2 + C 4 * X + C 1 := by
  apply factor_pair
  · unfold leftT rightT; ring
  · unfold leftT rightT
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]

theorem factorH : (X - C leftH)*(X - C rightH) = X^2 + C 3 * X + C (1/3) := by
  apply factor_pair
  · unfold leftH rightH; ring
  · unfold leftH rightH
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 69 by norm_num)]

@[local simp] theorem C_num (n : ℕ) [n.AtLeastTwo] :
    C (ofNat(n) : ℝ) = (ofNat(n) : ℝ[X]) := map_ofNat _ _

theorem rootsH1 : ExactRoots (h 1) [] := by
  apply ExactRoots.of_factor 1 one_ne_zero
  simp [h1, overR, linear]

theorem rootsH2 : ExactRoots (h 2) [-(1/2)] := by
  apply ExactRoots.of_factor 2 (by norm_num)
  have cancel : C (2 : ℝ) * C (1/2) = 1 := by rw [← map_mul]; norm_num
  rw [linear, linear, mul_one, map_neg, sub_neg_eq_add, mul_add, cancel]
  norm_num [overR, h2, add_comm]

theorem rootsH3 : ExactRoots (h 3) [leftH, rightH] := by
  apply ExactRoots.of_factor 3 (by norm_num)
  have cancel : C (3 : ℝ) * C (1/3) = 1 := by rw [← map_mul]; norm_num
  rw [linear, linear, linear, mul_one, factorH, mul_add, cancel]
  norm_num [overR, h3]
  ring

theorem rootsT2 : ExactRoots (theta 2) [0] := by
  apply ExactRoots.of_factor 1 one_ne_zero
  simp [theta2, overR, linear]

theorem rootsT3 : ExactRoots (theta 3) [-1, 0] := by
  apply ExactRoots.of_factor 2 (by norm_num)
  norm_num [theta3, overR, linear]
  ring

theorem rootsT4 : ExactRoots (theta 4) [leftT, rightT, 0] := by
  apply ExactRoots.of_factor 1 one_ne_zero
  rw [linear, linear, ← mul_assoc (X - C leftT), factorT]
  norm_num [theta4, overR, linear]
  ring

theorem bounds3 : 5/3 < √(3 : ℝ) ∧ √(3 : ℝ) < 7/4 := by
  have e := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have n := Real.sqrt_nonneg (3 : ℝ)
  constructor <;> nlinarith

theorem bounds69 : 8 < √(69 : ℝ) ∧ √(69 : ℝ) < 9 := by
  have e := Real.sq_sqrt (show (0 : ℝ) ≤ 69 by norm_num)
  have n := Real.sqrt_nonneg (69 : ℝ)
  constructor <;> nlinarith

theorem ordered : leftT < leftH ∧ leftH < rightT ∧ rightT < rightH ∧ rightH < 0 := by
  obtain ⟨a,b⟩ := bounds3
  obtain ⟨c,d⟩ := bounds69
  unfold leftT rightT leftH rightH
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem values :
    (overR (h 3)).eval leftT = -2 - 3*leftT ∧
    (overR (h 3)).eval rightT = -2 - 3*rightT ∧
    (overR (h 3)).eval 0 = 1 := by
  have e := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  norm_num [overR, h3, leftT, rightT]
  constructor <;> nlinarith

theorem signs : 0 < (overR (h 3)).eval leftT ∧ (overR (h 3)).eval rightT < 0 ∧
    0 < (overR (h 3)).eval 0 := by
  rw [values.1, values.2.1, values.2.2]
  unfold leftT rightT
  have t := bounds3.1
  exact ⟨by linarith, by linarith, by norm_num⟩

/-- Strict alternation, starting and ending with the second list. -/
inductive Gaps : List ℝ → List ℝ → Prop
  | single (x : ℝ) : Gaps [] [x]
  | step {a b c : ℝ} {l r : List ℝ} :
      a < b → b < c → Gaps l (c :: r) → Gaps (b :: l) (a :: c :: r)

def RealRooted (f : ℤ[X]) : Prop :=
  overR f ≠ 0 ∧ (overR f).roots.card = f.natDegree

theorem ExactRoots.real {f : ℤ[X]} {l : List ℝ} (e : ExactRoots f l) : RealRooted f := by
  refine ⟨e.ne, ?_⟩
  rw [e.degree, e.roots]
  simp

def StrictInterlaces (f g : ℤ[X]) : Prop :=
  ∃ l r, ExactRoots f l ∧ ExactRoots g r ∧ Gaps l r

theorem alternate (m : ℕ) (lo : 2 ≤ m) (hi : m ≤ 4) :
    StrictInterlaces (h (m-1)) (theta m) := by
  have : m = 2 ∨ m = 3 ∨ m = 4 := by omega
  rcases this with rfl | rfl | rfl
  · exact ⟨_, _, rootsH1, rootsT2, .single 0⟩
  · exact ⟨_, _, rootsH2, rootsT3, .step (by norm_num) (by norm_num) (.single 0)⟩
  · obtain ⟨a,b,c,d⟩ := ordered
    exact ⟨_, _, rootsH3, rootsT4, .step a b (.step c d (.single 0))⟩

/-- A strict form of the rank-four test: none of the theta polynomials vanish. -/
structure StrongFour (H T : ℕ → ℤ[X]) : Prop where
  hReal : ∀ m, 2 ≤ m → m ≤ 3 → RealRooted (H m)
  tNonneg : ∀ m, 2 ≤ m → m ≤ 4 → ∀ i, 0 ≤ (T m).coeff i
  tDegree : ∀ m, 2 ≤ m → m ≤ 4 → (T m).natDegree = m-1
  tReal : ∀ m, 2 ≤ m → m ≤ 4 → RealRooted (T m)
  inter : ∀ m, 2 ≤ m → m ≤ 4 → StrictInterlaces (H (m-1)) (T m)

theorem strong : StrongFour h theta := by
  refine ⟨?_, theta_nonneg, ?_, ?_, alternate⟩
  · intro m lo hi
    have : m = 2 ∨ m = 3 := by omega
    rcases this with rfl | rfl
    · exact rootsH2.real
    · exact rootsH3.real
  · intro m lo hi
    have : m = 2 ∨ m = 3 ∨ m = 4 := by omega
    rcases this with rfl | rfl | rfl
    · exact rootsT2.degree
    · exact rootsT3.degree
    · exact rootsT4.degree
  · intro m lo hi
    obtain ⟨_, _, _, e, _⟩ := alternate m lo hi
    exact e.real

theorem combined : StrongFour h theta ∧ StrictMono rowMap ∧ StrictMono colMap ∧
    ((lace rows).submatrix rowMap colMap).det = -232 ∧ ¬ TN (lace rows) :=
  ⟨strong, row_mono, col_mono, det_minor, lace_not_TN⟩

/- A direct check of the formal rank-four face transform. We do not need
   to assume a difference recursion for the monomial images. -/

/-- Number of refined i-vertex faces with this particular s-face as
minimal carrier, calculated as restriction minus boundary. -/
def carrier (F : ℕ → List ℤ) (s i : ℕ) : ℤ :=
  ((F s)[i]?.getD 0) - ((boundary F s)[i]?.getD 0)

/-- The face-vector map, summing over carrier sizes. -/
def subdivide (F : ℕ → List ℤ) (f : List ℤ) : List ℤ :=
  (List.range 5).map fun i =>
    ∑ s ∈ Finset.range 5, (f[s]?.getD 0) * carrier F s i

/-- Coefficients of t^j (1+t)^(4-j). -/
def preimageX (j : Fin 5) : List ℤ :=
  (List.range 5).map fun i =>
    if j.val ≤ i then ((4-j.val).choose (i-j.val) : ℤ) else 0

theorem preimageX_eq (j : Fin 5) : hPoly 4 (preimageX j) = X^j.val := by
  fin_cases j <;> norm_num [hPoly, preimageX, List.range_succ, Finset.sum_range_succ,
    Nat.choose] <;> ring

def transformed (F : ℕ → List ℤ) (j : Fin 5) : ℤ[X] :=
  hPoly 4 (subdivide F (preimageX j))

def images : Fin 5 → List ℤ :=
  ![[1,30,113,142,58], [0,18,89,129,58], [0,10,68,116,58],
    [0,5,50,103,58], [0,2,35,90,58]]

theorem face_images : ∀ j : Fin 5, subdivide faces (preimageX j) = images j := by
  decide

theorem transform_eq : transformed faces = rows := by
  funext j
  rw [transformed, face_images, rows_eq]
  fin_cases j <;> norm_num [images, hPoly, Finset.sum_range_succ, pack, table] <;> ring

/-- Compatibility of restriction and carrier counts, including empty faces.
Only dimensions present in rank four are tested. -/
def CompatibleCounts (F : ℕ → List ℤ) : Prop :=
  ∀ s i : Fin 5, 0 ≤ carrier F s.val i.val ∧
    ((F s.val)[i.val]?.getD 0) =
      ∑ k ∈ Finset.range (s.val+1), (s.val.choose k : ℤ) * carrier F k i.val

theorem compatible : CompatibleCounts faces := by
  unfold CompatibleCounts
  decide

def arrayH (F : ℕ → List ℤ) (m : ℕ) := hPoly m (F m)

def arrayTheta (F : ℕ → List ℤ) (m : ℕ) :=
  arrayH F m - hPoly (m-1) (boundary F m)

/-- Both tests take the same restriction counts as input. This is a
statement about numerical arrays, not about geometric realizability. -/
theorem face_array_result :
    CompatibleCounts faces ∧ StrongFour (arrayH faces) (arrayTheta faces) ∧
    transformed faces = rows ∧ StrictMono rowMap ∧ StrictMono colMap ∧
    ((lace (transformed faces)).submatrix rowMap colMap).det = -232 ∧
    ¬ TN (lace (transformed faces)) := by
  rw [transform_eq]
  exact ⟨compatible, strong, rfl, row_mono, col_mono, det_minor, lace_not_TN⟩

/-- Any h-transformation obeying the face-vector law on formal vectors
of length five has the indicated minor on monomial images. -/
theorem for_transform (U : ℤ[X] → ℤ[X])
    (law : ∀ f : List ℤ, f.length = 5 → U (hPoly 4 f) = hPoly 4 (subdivide faces f)) :
    StrongFour h theta ∧ (fun j : Fin 5 => U (X^j.val)) = rows ∧
    ((lace (fun j => U (X^j.val))).submatrix rowMap colMap).det = -232 ∧
    ¬ TN (lace (fun j => U (X^j.val))) := by
  have e : (fun j : Fin 5 => U (X^j.val)) = rows := by
    rw [← transform_eq]
    funext j
    rw [← preimageX_eq j, law _ (by simp [preimageX])]
    rfl
  rw [e]
  exact ⟨strong, rfl, det_minor, lace_not_TN⟩

#print axioms face_array_result
#print axioms for_transform
#print axioms combined
#print axioms signs
#print axioms ExactRoots.iff_eval
end Strong
