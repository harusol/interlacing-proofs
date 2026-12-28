import TNProductDiff

noncomputable section
namespace Spline.Grid
open Finset

theorem image_erase_of_injective {g : ℕ → ℕ} (hg : Function.Injective g) (s : Finset ℕ) (a : ℕ) :
    (s.erase a).image g = (s.image g).erase (g a) := by
  ext x
  simp only [mem_image, mem_erase]
  constructor
  · rintro ⟨j, ⟨hj,h⟩, rfl⟩
    exact ⟨hg.ne hj, j, h, rfl⟩
  · rintro ⟨hx, j, hj, rfl⟩
    exact ⟨j, ⟨fun h => hx (congrArg g h), hj⟩, rfl⟩

def win (g : ℕ → ℕ) (m i : ℕ) := (Icc i (i+m)).image g

theorem ends {g : ℕ → ℕ} (hg : StrictMono g) (m i : ℕ) :
    (win g (m+1) i).erase (g i) = win g m (i+1) ∧
    (win g (m+1) i).erase (g (i+(m+1))) = win g m i := by
  have h (a : ℕ) : (win g (m+1) i).erase (g a) =
      ((Icc i (i+(m+1))).erase a).image g := by
    rw [win, image_erase_of_injective hg.injective]
  constructor <;> rw [h, win] <;> congr 1 <;> ext <;> simp only [mem_erase, mem_Icc] <;> omega

def skip (p i : ℕ) := if i < p then i else i+1

theorem skip_win (g : ℕ → ℕ) (hg : StrictMono g) (m i p : ℕ) :
    win (g ∘ skip p) m i = (win g (m+1) i).erase (g (max i (min p (i+m+1)))) := by
  rw [win, win, ← image_image, ← image_erase_of_injective hg.injective]
  congr 1
  ext x
  simp only [mem_image, mem_erase, mem_Icc, skip]
  constructor
  · rintro ⟨j, hj, rfl⟩
    split <;> omega
  · intro h
    by_cases hx : x < p
    · exact ⟨x, by omega, if_pos hx⟩
    · exact ⟨x-1, by omega, by split <;> omega⟩

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

def rows (f : ℕ → ℕ → R) (g : ℕ → ℕ) (m : ℕ) : Matrix ℕ ℕ R :=
  fun i l => dd (f l) (win g m i)

theorem tn_skip (f : ℕ → ℕ → R) {g : ℕ → ℕ} (hg : StrictMono g) (m p : ℕ)
    (ht : TN (rows f g m)) : TN (rows f (g ∘ skip p) m) := by
  let k := fun i => max i (min p (i+m+1))
  let a := fun i => ((g (k i) : R) - g i) / (g (i+(m+1)) - g i : R)
  let b := fun i => ((g (i+(m+1)) : R) - g (k i)) / (g (i+(m+1)) - g i : R)
  let U : Matrix ℕ ℕ R := fun i j => if j = i then a i else if j = i+1 then b i else 0
  have hU : TN U := by
    apply TN.of_noncrossing
    · intro i j
      have h1 : g i ≤ g (k i) := hg.monotone (le_max_left _ _)
      have h2 : g (k i) ≤ g (i+(m+1)) := hg.monotone (by unfold k; omega)
      have h3 := h1.trans h2
      dsimp only [U, a, b]
      split_ifs <;> first | exact le_rfl | apply div_nonneg <;> apply sub_nonneg.mpr <;> exact_mod_cast (by assumption : _ ≤ _)
    · intro i i' j j' hj h h'
      dsimp only [U] at h h'
      split_ifs at h h' <;> first | contradiction | omega
  apply hU.localProduct ht
  intro i l
  refine ⟨{i, i+1}, ?_, ?_⟩
  · intro j hj
    simp only [mem_insert, mem_singleton, not_or] at hj
    simp [U, hj]
  · rw [sum_insert (by simp), sum_singleton]
    simp only [U, if_true, Nat.succ_ne_self, if_false, rows, skip_win g hg]
    have hm (j) (h : i ≤ j ∧ j ≤ i+(m+1)) : g j ∈ win g (m+1) i :=
      mem_image_of_mem _ (mem_Icc.mpr h)
    rw [dd_mix _ _ (hm i (by omega)) (hm (i+(m+1)) (by omega))
      (hm (k i) (by unfold k; omega)) (hg (by omega)), (ends hg m i).1, (ends hg m i).2]

#print axioms tn_skip
end Spline.Grid
