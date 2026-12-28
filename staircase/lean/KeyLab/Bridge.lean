import KeyLab.Operators

/-!
The boundary identity for a direct sum. We work at the level of words.
The only restriction on the left block is the range of its letters.
The indexing of the first block is 0,...,p-1 and of the second is p,...,p+q-1.
-/

namespace KeyLab
noncomputable section
open MvPolynomial Finset

abbrev Word := List ℕ

def Valid (p : ℕ) (a : Word) : Prop := ∀ i ∈ a, i+1 < p

def act : Word → Poly → Poly
  | [], f => f
  | i :: a, f => D i (act a f)

def block (p : ℕ) (a b : Word) := a ++ b.map (fun j => p+j)

/-- Monomial with exponents k(n-1), k(n-2), ..., k, 0. -/
def seed (n k : ℕ) : Poly := ∏ i ∈ range n, X i ^ (k * (n-1-i))
def det (n : ℕ) : Poly := ∏ i ∈ range n, X i
def key (n : ℕ) (a : Word) (k : ℕ) : Poly := act a (seed n k)
def P (n : ℕ) (a : Word) (k : ℕ) : ℤ := atOne (key n a k)

/-- p is the length of the first block. The outermost operator exchanges
values p-1 and p, the last of the left alphabet and the first of the right. -/
def Q (p q : ℕ) (a b : Word) (k : ℕ) : ℤ :=
  P (p+q) ((p-1) :: block p a b) k

def R (p : ℕ) (a : Word) (k : ℕ) : ℤ :=
  2 * Q p 1 a [] k - ((k : ℤ) + 1) * P p a k

def L (q : ℕ) (b : Word) (k : ℕ) : ℤ :=
  2 * Q 1 q [] b k - ((k : ℤ) + 1) * P q b k

@[simp] theorem valid_nil (n : ℕ) : Valid n [] := by simp [Valid]

theorem act_append (a b : Word) (f : Poly) : act (a ++ b) f = act a (act b f) := by
  induction a <;> simp [act, *]

theorem act_mul (a : Word) {g : Poly} (hg : ∀ i ∈ a, σ i g = g) (f : Poly) :
    act a (g * f) = g * act a f := by
  induction a with
  | nil => rfl
  | cons i a ih =>
    simp only [act, ih (fun j hj => hg j (List.mem_cons_of_mem _ hj))]
    exact D_mul (hg i (List.mem_cons_self ..)) _

theorem act_shift (p : ℕ) (b : Word) (f : Poly) :
    act (b.map (fun j => p+j)) (shift p f) = shift p (act b f) := by
  induction b <;> simp [act, *, D_shift]

theorem seed_split (p q k : ℕ) :
    seed (p+q) k = (det p ^ (k*q) * seed p k) * shift p (seed q k) := by
  unfold seed det
  rw [prod_range_add, ← prod_pow, ← prod_mul_distrib, map_prod]
  congr 1
  · refine prod_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    rw [← pow_add, ← Nat.mul_add]
    congr 2
    omega
  · refine prod_congr rfl fun i _ => ?_
    rw [map_pow, rename_X]
    congr 2
    omega

theorem σ_det_left {i p : ℕ} (hi : i+1 < p) : σ i (det p) = det p := by
  unfold det
  rw [map_prod]
  refine prod_equiv (s i) ?_ (fun j _ => rename_X _ _)
  intro j
  simp only [mem_range, s, Equiv.swap_apply_def]
  split_ifs <;> omega

theorem σ_det_right {i p : ℕ} (hi : p ≤ i) : σ i (det p) = det p := by
  unfold det
  rw [map_prod]
  refine prod_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  rw [rename_X, s_out (by omega) (by omega)]

theorem σ_seed_right {i p : ℕ} (hi : p ≤ i) (k : ℕ) : σ i (seed p k) = seed p k := by
  unfold seed
  rw [map_prod]
  refine prod_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  rw [map_pow, rename_X, s_out (by omega) (by omega)]

theorem σ_shift_left {i p : ℕ} (hi : i+1 < p) (f : Poly) : σ i (shift p f) = shift p f := by
  rw [rename_rename]
  have h : s i ∘ (fun j : ℕ => p+j) = (fun j : ℕ => p+j) := by
    funext j
    change s i (p+j) = p+j
    exact s_out (by omega) (by omega)
  rw [h]

/-- Factorization BEFORE specialization. In particular the determinant power
is retained, as required when an additional operator acts across the break. -/
theorem key_block {p : ℕ} {a : Word} (ha : Valid p a) (q : ℕ) (b : Word) (k : ℕ) :
    key (p+q) (block p a b) k =
      det p ^ (k*q) * key p a k * shift p (key q b k) := by
  have hb : ∀ i ∈ b.map (fun j => p+j), σ i (det p ^ (k*q) * seed p k) =
      det p ^ (k*q) * seed p k := by
    intro i hi
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi
    rw [map_mul, map_pow, σ_det_right (by omega), σ_seed_right (by omega)]
  have hd : ∀ i ∈ a, σ i (det p ^ (k*q)) = det p ^ (k*q) := by
    intro i hi
    rw [map_pow, σ_det_left (ha i hi)]
  have hs : ∀ i ∈ a, σ i (shift p (key q b k)) = shift p (key q b k) :=
    fun i hi => σ_shift_left (ha i hi) _
  unfold key block at *
  rw [seed_split, act_append, act_mul _ hb, act_shift, mul_comm _ (shift p _),
    act_mul _ hs, act_mul _ hd, mul_comm]

@[simp] theorem atOne_det (p : ℕ) : atOne (det p) = 1 := by
  simp [det]

theorem P_block {p : ℕ} {a : Word} (ha : Valid p a) (q : ℕ) (b : Word) (k : ℕ) :
    P (p+q) (block p a b) k = P p a k * P q b k := by
  rw [P, key_block ha]
  simp only [map_mul, map_pow, atOne_det, one_pow, one_mul, atOne_rename, P]

theorem pderiv_prod_range {p i : ℕ} (hi : p ≤ i) (m : ℕ → ℕ) :
    pderiv i (∏ j ∈ range p, (X j : Poly) ^ m j) = 0 := by
  apply pderiv_eq_zero_of_notMem_vars
  intro h
  obtain ⟨j, hj, hv⟩ := mem_biUnion.mp (vars_prod _ h)
  have hx := vars_pow _ _ hv
  rw [vars_X, mem_singleton] at hx
  rw [mem_range] at hj
  omega

theorem pderiv_det {p i : ℕ} (hi : p ≤ i) : pderiv i (det p) = 0 := by
  simpa only [pow_one, det] using pderiv_prod_range hi (fun _ => 1)

theorem pderiv_key {p i : ℕ} {a : Word} (ha : Valid p a) (hi : p ≤ i) (k : ℕ) :
    pderiv i (key p a k) = 0 := by
  unfold key
  induction a with
  | nil => exact pderiv_prod_range hi (fun j => k*(p-1-j))
  | cons j a ih =>
    have hj := ha j (List.mem_cons_self ..)
    exact pderiv_D_zero (by omega) (by omega)
      (ih (fun t ht => ha t (List.mem_cons_of_mem _ ht)))

theorem moment_det_last (p : ℕ) : moment p (det (p+1)) = 1 := by
  unfold det
  rw [prod_range_succ, moment_mul]
  change moment p (det p) * atOne (X p) + atOne (det p) * moment p (X p) = _
  rw [atOne_det, moment, pderiv_det le_rfl, moment, pderiv_X_self]
  simp

theorem moment_key_right {p q : ℕ} {a : Word} (ha : Valid (p+1) a) (b : Word) (k : ℕ) :
    moment p (key (p+1+q) (block (p+1) a b) k) =
    ((k : ℤ) * q * P (p+1) a k + moment p (key (p+1) a k)) * P q b k := by
  rw [key_block ha, moment_mul, moment_shift_lower (by omega), mul_zero, add_zero,
    atOne_rename, moment_mul, moment_pow, moment_det_last, atOne_det,
    map_pow, atOne_det, one_pow, one_pow, one_mul, mul_one, mul_one, Nat.cast_mul]
  rfl

theorem moment_key_left {p q : ℕ} {a : Word} (ha : Valid (p+1) a) (b : Word) (k : ℕ) :
    moment (p+1) (key (p+1+q) (block (p+1) a b) k) =
    P (p+1) a k * moment 0 (key q b k) := by
  have hs : moment (p+1) (shift (p+1) (key q b k)) = moment 0 (key q b k) :=
    moment_shift (p+1) 0 _
  have hd : moment (p+1) (det (p+1)) = 0 := by
    rw [moment, pderiv_det le_rfl, map_zero]
  have hk : moment (p+1) (key (p+1) a k) = 0 := by
    rw [moment, pderiv_key ha le_rfl, map_zero]
  rw [key_block ha, moment_mul, hs, moment_mul, moment_pow, hd, hk]
  simp only [map_mul, map_pow, atOne_det, one_pow, one_mul, mul_zero, zero_mul,
    zero_add, P]

theorem Q_formula {p : ℕ} {a : Word} (ha : Valid (p+1) a) (q : ℕ) (b : Word) (k : ℕ) :
    Q (p+1) q a b k =
      (1 + (k : ℤ) * q) * P (p+1) a k * P q b k +
      moment p (key (p+1) a k) * P q b k - P (p+1) a k * moment 0 (key q b k) := by
  change atOne (D p (key (p+1+q) (block (p+1) a b) k)) = _
  rw [atOne_D, moment_key_right ha, moment_key_left ha]
  change P (p+1+q) (block (p+1) a b) k + _ - _ = _
  rw [P_block ha]
  ring

@[simp] theorem key_singleton (k : ℕ) : key 1 [] k = 1 := by
  simp [key, act, seed]

@[simp] theorem P_singleton (k : ℕ) : P 1 [] k = 1 := by simp [P]
@[simp] theorem moment_one (i : ℕ) : moment i 1 = 0 := by simp [moment]

theorem R_formula {p : ℕ} {a : Word} (ha : Valid (p+1) a) (k : ℕ) :
    R (p+1) a k = ((k : ℤ)+1) * P (p+1) a k + 2 * moment p (key (p+1) a k) := by
  rw [R, Q_formula ha]
  simp only [P_singleton, key_singleton, moment_one, Nat.cast_one]
  ring

theorem L_formula (q : ℕ) (b : Word) (k : ℕ) :
    L q b k = (1 + (2*(q : ℤ)-1)*k) * P q b k - 2 * moment 0 (key q b k) := by
  rw [L, Q_formula (valid_nil (0+1))]
  simp only [Nat.zero_add, P_singleton, key_singleton, moment_one]
  ring

/-- Equation (1) in BRIDGE.md, for every nonempty first alphabet.
The right word may be arbitrary, in particular any valid second-block word. -/
theorem bridge {p : ℕ} {a : Word} (hp : 0 < p) (ha : Valid p a)
    (q : ℕ) (b : Word) (k : ℕ) :
    2 * Q p q a b k = R p a k * P q b k + P p a k * L q b k := by
  cases p with
  | zero => omega
  | succ p =>
    rw [Q_formula ha, R_formula ha, L_formula]
    ring

end
end KeyLab
