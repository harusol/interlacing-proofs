import FiniteKey.Definitions
import KeyLab.Permutations

/-! The rank-n permutation model is equivalent to permutations of Fin n. -/
namespace Staircase
noncomputable section
open Finset

variable {n : ℕ}

def extendFun (w : Sym n) (j : ℕ) := if h : j < n then (w ⟨j,h⟩).val else j

lemma extendFun_val (w : Sym n) (i : Fin n) : extendFun w i.val = (w i).val := by
  rw [extendFun,dif_pos i.isLt]

lemma extendFun_inv (w : Sym n) (j : ℕ) : extendFun w.symm (extendFun w j) = j := by
  by_cases hj : j < n
  · rw [show extendFun w j = (w ⟨j,hj⟩).val from extendFun_val w ⟨j,hj⟩,
      extendFun_val,Equiv.symm_apply_apply]
  simp [extendFun,hj]

def extend (w : Sym n) : KeyLab.Perm where
  toFun := extendFun w
  invFun := extendFun w.symm
  left_inv := extendFun_inv w
  right_inv := extendFun_inv w.symm

theorem extend_val (w : Sym n) (i : Fin n) : extend w i.val = (w i).val := extendFun_val w i

theorem extend_rank (w : Sym n) : KeyLab.InRank n (extend w) :=
  fun _ hj => dif_neg (not_lt_of_ge hj)

def restrict {z : KeyLab.Perm} (hz : KeyLab.InRank n z) : Sym n where
  toFun i := ⟨z i,hz.lt i.isLt⟩
  invFun i := ⟨z.symm i,hz.inv.lt i.isLt⟩
  left_inv i := Fin.ext (z.symm_apply_apply i.val)
  right_inv i := Fin.ext (z.apply_symm_apply i.val)

@[simp] theorem restrict_extend (w : Sym n) : restrict (extend_rank w) = w := by
  ext i
  exact extend_val w i

@[simp] theorem extend_restrict {z : KeyLab.Perm} (hz : KeyLab.InRank n z) :
    extend (restrict hz) = z := by
  ext j
  by_cases hj : j < n
  · exact extend_val (restrict hz) ⟨j,hj⟩
  rw [extend_rank _ j (by omega),hz j (by omega)]

def rankEquiv (n : ℕ) : Sym n ≃ {z : KeyLab.Perm // KeyLab.InRank n z} where
  toFun w := ⟨extend w,extend_rank w⟩
  invFun z := restrict z.2
  left_inv := restrict_extend
  right_inv z := Subtype.ext (extend_restrict z.2)

theorem extend_injective : Function.Injective (extend (n := n)) := by
  intro w g h
  exact (rankEquiv n).injective (Subtype.ext h)

lemma simple_val (i : Letter n) (j : Fin n) :
    (simple i j).val = KeyLab.s i.val j.val := by
  by_cases a : j = lo i
  · subst j
    rw [simple,Equiv.swap_apply_left]
    exact (KeyLab.s_left i.val).symm
  by_cases b : j = hi i
  · subst j
    rw [simple,Equiv.swap_apply_right]
    exact (KeyLab.s_right i.val).symm
  rw [simple,Equiv.swap_apply_of_ne_of_ne a b]
  exact (KeyLab.s_out (fun he => a (Fin.ext he)) (fun he => b (Fin.ext he))).symm

theorem extend_left (i : Letter n) (w : Sym n) :
    extend (simple i * w) = KeyLab.left i.val (extend w) := by
  ext j
  rw [KeyLab.left_apply]
  by_cases hj : j < n
  · have aux (k : Fin n) : extend (simple i * w) k.val = KeyLab.s i.val (extend w k.val) := by
      rw [extend_val,extend_val]
      exact simple_val i (w k)
    exact aux ⟨j,hj⟩
  have := i.isLt
  rw [extend_rank _ j (by omega),extend_rank _ j (by omega),KeyLab.s_out (by omega) (by omega)]

lemma ascent_iff (i : Letter n) (w : Sym n) :
    w.symm (lo i) < w.symm (hi i) ↔ KeyLab.Ascent i.val (extend w) := by
  change (w.symm (lo i)).val < (w.symm (hi i)).val ↔ _
  rw [← extend_val w.symm,← extend_val w.symm]
  rfl

theorem leftStep_iff (w g : Sym n) :
    LeftStep w g ↔ KeyLab.LeftCover n (extend w) (extend g) := by
  constructor
  · rintro ⟨i,rfl,h⟩
    have := i.isLt
    exact ⟨extend_rank w,i.val,by omega,(ascent_iff i w).mp h,extend_left i w⟩
  rintro ⟨_,i,hi,h,he⟩
  let a : Letter n := ⟨i,by omega⟩
  exact ⟨a,extend_injective (he.trans (extend_left a w).symm),(ascent_iff a w).mpr h⟩

theorem indecomposable_iff (w : Sym n) :
    Indecomposable w ↔ ∀ r, 0 < r → r < n → ∃ i, i < r ∧ r ≤ extend w i := by
  constructor
  · intro h r hr hn
    obtain ⟨i,h₁,h₂⟩ := h r hr hn
    exact ⟨i.val,h₁,by rwa [extend_val]⟩
  intro h r hr hn
  obtain ⟨i,h₁,h₂⟩ := h r hr hn
  let j : Fin n := ⟨i,h₁.trans hn⟩
  exact ⟨j,h₁,by rw [← extend_val w j]; exact h₂⟩

theorem inversions_eq (w : Sym n) : inversions w = KeyLab.invCount n (extend w) := by
  unfold inversions KeyLab.invCount KeyLab.invSet
  refine card_bij (fun p _ => (p.1.val,p.2.val)) ?_ ?_ ?_
  · rintro ⟨i,j⟩ hij
    obtain ⟨_,h,h'⟩ := mem_filter.mp hij
    apply mem_filter.mpr
    refine ⟨mem_product.mpr ⟨mem_range.mpr i.isLt,mem_range.mpr j.isLt⟩,h,?_⟩
    change extend w j.val < extend w i.val
    rw [extend_val,extend_val]
    exact h'
  · rintro ⟨i,j⟩ _ ⟨u,v⟩ _ he
    exact Prod.ext (Fin.ext (congrArg Prod.fst he)) (Fin.ext (congrArg Prod.snd he))
  rintro ⟨i,j⟩ hij
  obtain ⟨h,h₁,h₂⟩ := mem_filter.mp hij
  obtain ⟨hi,hj⟩ := mem_product.mp h
  let a : Fin n := ⟨i,mem_range.mp hi⟩
  let b : Fin n := ⟨j,mem_range.mp hj⟩
  refine ⟨(a,b),mem_filter.mpr ⟨mem_univ _,h₁,?_⟩,rfl⟩
  change (w b).val < (w a).val
  rw [← extend_val w b,← extend_val w a]
  exact h₂

def erase (a : Word n) : KeyLab.Word := a.map Fin.val

theorem erase_valid (a : Word n) : KeyLab.Valid n (erase a) := by
  intro j hj
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hj
  have := i.isLt
  omega

theorem valid_erase {b : KeyLab.Word} (hb : KeyLab.Valid n b) :
    ∃ a : Word n, erase a = b := by
  induction b with
  | nil => exact ⟨[],rfl⟩
  | cons i b ih =>
    obtain ⟨a,rfl⟩ := ih hb.tail
    have := hb.head
    exact ⟨⟨i,by omega⟩::a,rfl⟩

lemma wordPerm_cons (i : Letter n) (a : Word n) :
    wordPerm (i::a) = simple i * wordPerm a := by simp [wordPerm]

theorem extend_word (a : Word n) : extend (wordPerm a) = KeyLab.perm (erase a) := by
  induction a with
  | nil =>
    ext j
    change extendFun (wordPerm ([] : Word n)) j = j
    simp [extendFun,wordPerm]
  | cons i a ih =>
    rw [wordPerm_cons,extend_left,ih]
    rfl

theorem word_iff (w : Sym n) (a : Word n) :
    wordPerm a = w ↔ KeyLab.perm (erase a) = extend w := by
  rw [← extend_word]
  exact extend_injective.eq_iff.symm

theorem shortest_iff (w : Sym n) (a : Word n) :
    Shortest w a ↔ KeyLab.perm (erase a) = extend w ∧ KeyLab.Reduced (erase a) := by
  constructor
  · obtain ⟨b,hb,hr,he⟩ := (extend_rank w).representation
    obtain ⟨c,rfl⟩ := valid_erase hb
    rintro ⟨h,hm⟩
    have hw := (word_iff w a).mp h
    have hmin := hm c ((word_iff w c).mpr he)
    have hle : (erase a).length ≤ (erase c).length := by simpa [erase] using hmin
    have hperm := hw.trans he.symm
    exact ⟨hw,(KeyLab.reduced_congr hperm
      (le_antisymm hle (hr.le_length hperm.symm))).mpr hr⟩
  rintro ⟨h,hr⟩
  refine ⟨(word_iff w a).mpr h,fun b hb => ?_⟩
  simpa [erase] using hr.le_length (h.trans ((word_iff w b).mp hb).symm)

theorem shortest_exists (w : Sym n) : ∃ a, Shortest w a := by
  obtain ⟨b,hb,hr,he⟩ := (extend_rank w).representation
  obtain ⟨a,rfl⟩ := valid_erase hb
  exact ⟨a,(shortest_iff w a).mpr ⟨he,hr⟩⟩

theorem shortest_length {w : Sym n} {a : Word n} (ha : Shortest w a) :
    inversions w = a.length := by
  obtain ⟨he,hr⟩ := (shortest_iff w a).mp ha
  rw [inversions_eq,← he,(KeyLab.reduced_iff (erase_valid a)).mp hr,erase,List.length_map]

end
end Staircase
