import KeyLab.Bridge

/-!
Permutation semantics of the words. A permutation of rank n fixes the labels
outside [0,n). A reduced word is characterized by adding one inversion at every
left multiplication. The characterization is proved equivalent to minimum length.
-/

namespace KeyLab
open Finset
abbrev Perm := Equiv.Perm ℕ

/-- Left multiplication swaps the two VALUES, regardless of their positions. -/
def left (i : ℕ) (w : Perm) : Perm := w.trans (s i)

@[simp] lemma left_apply (i : ℕ) (w : Perm) (x : ℕ) : left i w x = s i (w x) := rfl

@[simp] lemma left_inv (i : ℕ) (w : Perm) (x : ℕ) :
    (left i w).symm x = w.symm (s i x) := rfl

@[simp] lemma left_left (i : ℕ) (w : Perm) : left i (left i w) = w := by
  ext
  simp [s]

def perm : Word → Perm
  | [] => Equiv.refl _
  | i :: a => left i (perm a)

def InRank (n : ℕ) (w : Perm) := ∀ j, n ≤ j → w j = j
def Ascent (i : ℕ) (w : Perm) := w.symm i < w.symm (i+1)
def Descent (i : ℕ) (w : Perm) := w.symm (i+1) < w.symm i

def invSet (n : ℕ) (w : Perm) : Finset (ℕ × ℕ) :=
  ((range n) ×ˢ (range n)).filter (fun a => a.1 < a.2 ∧ w a.2 < w a.1)

def invCount (n : ℕ) (w : Perm) := (invSet n w).card

/-- One step in left weak order, with explicit rank and direction. -/
def LeftCover (n : ℕ) (w u : Perm) :=
  InRank n w ∧ ∃ i, i+1 < n ∧ Ascent i w ∧ u = left i w

def Reduced : Word → Prop
  | [] => True
  | i :: a => Reduced a ∧ Ascent i (perm a)

lemma Valid.tail {n i : ℕ} {a : Word} (h : Valid n (i :: a)) : Valid n a :=
  fun j hj => h j (List.mem_cons_of_mem _ hj)

lemma Valid.head {n i : ℕ} {a : Word} (h : Valid n (i :: a)) : i+1 < n :=
  h i (List.mem_cons_self ..)

lemma valid_cons {n i : ℕ} {a : Word} (hi : i+1 < n) (ha : Valid n a) : Valid n (i :: a) := by
  intro j hj
  rcases List.mem_cons.mp hj with rfl | hj
  · exact hi
  exact ha _ hj

theorem Valid.mono {n m : ℕ} {a : Word} (h : Valid n a) (hn : n ≤ m) : Valid m a :=
  fun _ hi => lt_of_lt_of_le (h _ hi) hn

theorem exists_valid (a : Word) : ∃ n, Valid n a := by
  induction a with
  | nil => exact ⟨0, valid_nil _⟩
  | cons i a ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n+i+2, valid_cons (by omega) (hn.mono (by omega))⟩

lemma InRank.inv {n : ℕ} {w : Perm} (h : InRank n w) : InRank n w.symm := by
  intro j hj
  exact (w.symm_apply_eq.mpr (h _ hj).symm)

lemma InRank.lt {n j : ℕ} {w : Perm} (h : InRank n w) (hj : j < n) : w j < n := by
  by_contra! hle
  have he := h.inv (w j) hle
  rw [Equiv.symm_apply_apply] at he
  omega

lemma InRank.leftStep {n i : ℕ} {w : Perm} (h : InRank n w) (hi : i+1 < n) :
    InRank n (left i w) := by
  intro j hj
  rw [left_apply, h j hj, s_out (by omega) (by omega)]

theorem Valid.inRank {n : ℕ} {a : Word} (h : Valid n a) : InRank n (perm a) := by
  induction a with
  | nil => exact fun _ _ => rfl
  | cons i a ih => exact (ih h.tail).leftStep h.head

lemma ascent_or_descent (i : ℕ) (w : Perm) : Ascent i w ∨ Descent i w :=
  lt_or_gt_of_ne (w.symm.injective.ne (by omega : i ≠ i+1))

lemma Descent.asc {i : ℕ} {w : Perm} (h : Descent i w) : Ascent i (left i w) := by
  simpa only [Ascent, left_inv, s_left, s_right] using h

lemma Ascent.desc {i : ℕ} {w : Perm} (h : Ascent i w) : Descent i (left i w) := by
  simpa only [Descent, left_inv, s_left, s_right] using h

lemma Descent.bound {n i : ℕ} {w : Perm} (h : Descent i w) (hw : InRank n w) :
    i+1 < n := by
  by_contra! hle
  unfold Descent at h
  rw [hw.inv _ hle] at h
  by_cases hi : n ≤ i
  · rw [hw.inv _ hi] at h
    omega
  have hlt := hw.inv.lt (by omega : i < n)
  omega

lemma s_lt_iff (i x y : ℕ) :
    s i x < s i y ↔ (x < y ∧ ¬ (x = i ∧ y = i+1)) ∨ (x = i+1 ∧ y = i) := by
  simp only [s, Equiv.swap_apply_def]
  split_ifs <;> omega

/-- Exactly one inversion is inserted. The old positions, not the two values,
form that new inversion. -/
theorem invSet_left {n i : ℕ} {w : Perm} (hw : InRank n w) (hi : i+1 < n)
    (ha : Ascent i w) :
    invSet n (left i w) = insert (w.symm i, w.symm (i+1)) (invSet n w) := by
  have h₀ := hw.inv.lt (by omega : i < n)
  have h₁ := hw.inv.lt hi
  unfold Ascent at ha
  ext ⟨x,y⟩
  simp only [invSet, mem_filter, mem_product, mem_range, left_apply, mem_insert,
    Prod.mk.injEq, s_lt_iff, w.apply_eq_iff_eq_symm_apply]
  omega

theorem invCount_left {n i : ℕ} {w : Perm} (hw : InRank n w) (hi : i+1 < n)
    (ha : Ascent i w) : invCount n (left i w) = invCount n w + 1 := by
  unfold invCount
  rw [invSet_left hw hi ha, card_insert_of_notMem]
  simp [invSet]

theorem LeftCover.count {n : ℕ} {w u : Perm} (h : LeftCover n w u) :
    invCount n u = invCount n w + 1 := by
  obtain ⟨hw, i, hi, ha, rfl⟩ := h
  exact invCount_left hw hi ha

@[simp] theorem invCount_id (n : ℕ) : invCount n (Equiv.refl _) = 0 := by
  simp only [invCount, card_eq_zero, eq_empty_iff_forall_notMem]
  rintro ⟨x,y⟩
  simp only [invSet, mem_filter, Equiv.refl_apply]
  omega

theorem invCount_le_length {n : ℕ} {a : Word} (h : Valid n a) :
    invCount n (perm a) ≤ a.length := by
  induction a with
  | nil => simp [perm]
  | cons i a ih =>
    specialize ih h.tail
    rw [perm, List.length_cons]
    rcases ascent_or_descent i (perm a) with ha | hd
    · rw [invCount_left h.tail.inRank h.head ha]
      omega
    · have hc := invCount_left (h.tail.inRank.leftStep h.head) h.head hd.asc
      rw [left_left] at hc
      omega

theorem reduced_iff {n : ℕ} {a : Word} (h : Valid n a) :
    Reduced a ↔ invCount n (perm a) = a.length := by
  induction a with
  | nil => simp [perm, Reduced]
  | cons i a ih =>
    rw [perm, List.length_cons, Reduced, ih h.tail]
    rcases ascent_or_descent i (perm a) with ha | hd
    · rw [invCount_left h.tail.inRank h.head ha, and_iff_left ha, Nat.add_right_cancel_iff]
    · have hc := invCount_left (h.tail.inRank.leftStep h.head) h.head hd.asc
      rw [left_left] at hc
      have hb := invCount_le_length h.tail
      unfold Descent at hd
      unfold Ascent
      omega

lemma reduced_congr {a b : Word} (he : perm a = perm b) (hl : a.length = b.length) :
    Reduced a ↔ Reduced b := by
  obtain ⟨m, ha⟩ := exists_valid a
  obtain ⟨n, hb⟩ := exists_valid b
  rw [reduced_iff (ha.mono (by omega : m ≤ m+n)), reduced_iff (hb.mono (by omega : n ≤ m+n)),
    hl, he]

theorem Reduced.le_length {a b : Word} (ha : Reduced a) (he : perm a = perm b) :
    a.length ≤ b.length := by
  obtain ⟨m, h₁⟩ := exists_valid a
  obtain ⟨n, h₂⟩ := exists_valid b
  rw [← (reduced_iff (h₁.mono (by omega : m ≤ m+n))).mp ha, he]
  exact invCount_le_length (h₂.mono (by omega))

lemma exists_descent {w : Perm} (hw : w ≠ Equiv.refl _) : ∃ i, Descent i w := by
  by_contra! h
  have hm : StrictMono w.symm := strictMono_nat_of_lt_succ
    (fun i => (ascent_or_descent i w).resolve_right (h i))
  apply hw
  ext j
  change w j = j
  have h₁ := hm.id_le (w j)
  rw [Equiv.symm_apply_apply] at h₁
  have hm' : StrictMono w := by
    intro a b hab
    rw [← hm.lt_iff_lt, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact hab
  exact le_antisymm h₁ (hm'.id_le j)

theorem InRank.representation {n : ℕ} {w : Perm} (hw : InRank n w) :
    ∃ a, Valid n a ∧ Reduced a ∧ perm a = w := by
  induction d : invCount n w using Nat.strong_induction_on generalizing w with
  | h d ih =>
    by_cases h : w = Equiv.refl _
    · exact ⟨[], valid_nil n, trivial, h.symm⟩
    obtain ⟨i, hd⟩ := exists_descent h
    have hi := hd.bound hw
    have hm := hw.leftStep hi
    have hc := invCount_left hm hi hd.asc
    rw [left_left] at hc
    obtain ⟨a, ha, hr, he⟩ := ih (invCount n (left i w)) (by omega) hm rfl
    refine ⟨i::a, valid_cons hi ha, ⟨hr, ?_⟩, ?_⟩
    · rw [he]
      exact hd.asc
    rw [perm, he, left_left]

theorem reduced_iff_minimum (a : Word) :
    Reduced a ↔ ∀ b, perm a = perm b → a.length ≤ b.length := by
  refine ⟨fun h _ => h.le_length, fun h => ?_⟩
  obtain ⟨n, ha⟩ := exists_valid a
  obtain ⟨b, _, hb, he⟩ := ha.inRank.representation
  exact (reduced_congr he (le_antisymm (hb.le_length he) (h b he.symm))).mp hb

theorem perm_append (a b : Word) (x : ℕ) : perm (a ++ b) x = perm a (perm b x) := by
  induction a <;> simp [perm, *]

lemma perm_shift (p : ℕ) (b : Word) (x : ℕ) :
    perm (b.map (fun j => p+j)) (p+x) = p + perm b x := by
  induction b with
  | nil => rfl
  | cons i b ih =>
    simp only [List.map_cons, perm, left_apply, ih]
    exact congrFun (s_shift p i) (perm b x)

lemma perm_shift_lower {p x : ℕ} (hx : x < p) (b : Word) :
    perm (b.map (fun j => p+j)) x = x := by
  induction b with
  | nil => rfl
  | cons i b ih =>
    simp only [List.map_cons, perm, left_apply, ih]
    exact s_out (by omega) (by omega)

theorem perm_block_lower {p x : ℕ} (hx : x < p) (a b : Word) :
    perm (block p a b) x = perm a x := by
  rw [block, perm_append, perm_shift_lower hx]

theorem perm_block_upper {p : ℕ} {a : Word} (ha : Valid p a) (b : Word) (x : ℕ) :
    perm (block p a b) (p+x) = p + perm b x := by
  rw [block, perm_append, perm_shift, ha.inRank _ (by omega)]

theorem pos_block_lower {p x : ℕ} {a : Word} (ha : Valid p a) (hx : x < p) (b : Word) :
    (perm (block p a b)).symm x = (perm a).symm x := by
  rw [Equiv.symm_apply_eq, perm_block_lower (ha.inRank.inv.lt hx), Equiv.apply_symm_apply]

theorem pos_block_upper {p : ℕ} {a : Word} (ha : Valid p a) (b : Word) (x : ℕ) :
    (perm (block p a b)).symm (p+x) = p + (perm b).symm x := by
  rw [Equiv.symm_apply_eq, perm_block_upper ha, Equiv.apply_symm_apply]

theorem valid_block {p q : ℕ} {a b : Word} (ha : Valid p a) (hb : Valid q b) :
    Valid (p+q) (block p a b) := by
  intro i hi
  rcases List.mem_append.mp hi with hi | hi
  · exact ha.mono (by omega) _ hi
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
  have := hb j hj
  omega

theorem reduced_block {p : ℕ} {a b : Word} (ha : Valid p a) (ra : Reduced a) (rb : Reduced b) :
    Reduced (block p a b) := by
  induction a with
  | nil =>
    induction b with
    | nil => trivial
    | cons i b ih =>
      rw [Reduced] at rb
      change Reduced ((p+i) :: block p [] b)
      refine ⟨ih rb.1, ?_⟩
      change (perm (block p [] b)).symm (p+i) < (perm (block p [] b)).symm (p+(i+1))
      rw [pos_block_upper ha, pos_block_upper ha]
      exact Nat.add_lt_add_left rb.2 _
  | cons i a ih =>
    rw [Reduced] at ra
    have hi := ha.head
    refine ⟨ih ha.tail ra.1, ?_⟩
    change Ascent i (perm (block p a b))
    rw [Ascent, pos_block_lower ha.tail (by omega), pos_block_lower ha.tail hi]
    exact ra.2

theorem block_ascent {p : ℕ} {a : Word} (hp : 0 < p) (ha : Valid p a) (b : Word) :
    Ascent (p-1) (perm (block p a b)) := by
  rw [Ascent, Nat.sub_add_cancel hp, pos_block_lower ha (by omega)]
  have h := ha.inRank.inv.lt (by omega : p-1 < p)
  have he := pos_block_upper ha b 0
  rw [Nat.add_zero] at he
  omega

theorem boundary_cover {p q : ℕ} {a b : Word} (hp : 0 < p) (hq : 0 < q)
    (ha : Valid p a) (hb : Valid q b) :
    LeftCover (p+q) (perm (block p a b)) (perm ((p-1)::block p a b)) :=
  ⟨(valid_block ha hb).inRank, p-1, by omega, block_ascent hp ha b, rfl⟩

theorem boundary_reduced {p : ℕ} {a b : Word} (hp : 0 < p)
    (ha : Valid p a) (ra : Reduced a) (rb : Reduced b) :
    Reduced ((p-1)::block p a b) := ⟨reduced_block ha ra rb, block_ascent hp ha b⟩

end KeyLab
