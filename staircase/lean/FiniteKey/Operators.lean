import FiniteKey.Permutations
import KeyLab.Degree
import Mathlib.Algebra.BigOperators.Fin

/-!
The embedding by variable renaming takes every finite divided difference
to the old operator, and preserves specialization. Counting polynomials
and their ordinary generating numerators are unique.
-/
namespace Staircase
noncomputable section
variable {n : ℕ}

section Embed
open MvPolynomial

def embed (n : ℕ) := rename (R := ℤ) (Fin.val : Fin n → ℕ)

theorem reflect_embed (i : Letter n) (f : Poly n) :
    embed n (reflect i f) = KeyLab.σ i.val (embed n f) := by
  rw [embed,reflect,rename_rename,KeyLab.σ,rename_rename]
  rw [show Fin.val ∘ simple i = KeyLab.s i.val ∘ Fin.val by funext j;exact simple_val i j]

theorem pi_embed (i : Letter n) (f : Poly n) :
    embed n (pi i f) = KeyLab.D i.val (embed n f) := by
  symm
  apply KeyLab.D_unique
  have h := congrArg (embed n) (pi_spec i f)
  simp only [map_mul,map_sub,reflect_embed] at h
  unfold embed at h ⊢
  simp only [rename_X] at h
  exact h

theorem staircase_embed (n k : ℕ) : embed n (staircase n k) = KeyLab.seed n k := by
  rw [staircase,embed,map_prod,KeyLab.seed,Finset.prod_range]
  exact Finset.prod_congr rfl fun i _ => by rw [map_pow,rename_X]

theorem key_embed (a : Word n) (k : ℕ) : embed n (key a k) = KeyLab.key n (erase a) k := by
  induction a with
  | nil => exact staircase_embed n k
  | cons i a ih =>
    change embed n (pi i (key a k)) = KeyLab.D i.val (KeyLab.key n (erase a) k)
    rw [pi_embed,ih]

theorem specialize (a : Word n) (k : ℕ) : count a k = KeyLab.P n (erase a) k := by
  rw [KeyLab.P,← key_embed,KeyLab.atOne,embed,eval_rename]
  rfl

theorem key_independent {w : Sym n} {a b : Word n} (ha : Shortest w a) (hb : Shortest w b)
    (k : ℕ) : key a k = key b k := by
  obtain ⟨ea,ra⟩ := (shortest_iff w a).mp ha
  obtain ⟨eb,rb⟩ := (shortest_iff w b).mp hb
  apply rename_injective (R := ℤ) (Fin.val : Fin n → ℕ) Fin.val_injective
  change embed n (key a k) = embed n (key b k)
  rw [key_embed,key_embed,KeyLab.key,KeyLab.key,KeyLab.act_unique ra rb (ea.trans eb.symm)]

end Embed

open Polynomial

theorem counting_model (w : Sym n) : Counting w (KeyLab.specPoly (extend_rank w)) := by
  refine ⟨shortest_exists w,fun a ha k => ?_⟩
  obtain ⟨he,hr⟩ := (shortest_iff w a).mp ha
  rw [specialize,KeyLab.specPoly_eval _ hr he]

theorem counting_iff (w : Sym n) (P : Polynomial ℝ) :
    Counting w P ↔ P = KeyLab.specPoly (extend_rank w) := by
  constructor
  · intro hp
    obtain ⟨a,ha⟩ := hp.1
    apply eq_of_infinite_eval_eq
    have hi : Function.Injective (fun k : ℕ => (k : ℝ)) := Nat.cast_injective
    apply (Set.infinite_range_of_injective hi).mono
    rintro x ⟨k,rfl⟩
    exact (hp.2 a ha k).trans ((counting_model w).2 a ha k).symm
  rintro rfl
  exact counting_model w

theorem degree_eq {w : Sym n} {P : Polynomial ℝ} (hp : Counting w P) :
    P.natDegree = inversions w := by
  rw [(counting_iff w P).mp hp,KeyLab.specPoly_degree,inversions_eq]

theorem numerator_iff (w : Sym n) (f : Polynomial ℝ) :
    Numerator w f ↔ f = KeyLab.keyH (extend_rank w) := by
  constructor
  · rintro ⟨P,hp,he⟩
    apply Polynomial.coe_injective ℝ
    rw [KeyLab.keyH,KeyLab.H_spec,← (counting_iff w P).mp hp,he]
  rintro rfl
  exact ⟨_,counting_model w,KeyLab.H_spec _⟩

theorem counting_unique (w : Sym n) : ∃! P, Counting w P :=
  ⟨_,counting_model w,fun _ h => (counting_iff w _).mp h⟩

theorem numerator_unique (w : Sym n) : ∃! f, Numerator w f :=
  ⟨_,(numerator_iff w _).mpr rfl,fun _ h => (numerator_iff w _).mp h⟩

theorem numerator_restrict {z : KeyLab.Perm} (hz : KeyLab.InRank n z) (f : Polynomial ℝ) :
    Numerator (restrict hz) f ↔ f = KeyLab.keyH hz := by
  rw [numerator_iff]
  have h : KeyLab.keyH (extend_rank (restrict hz)) = KeyLab.keyH hz := by
    have aux {u v : KeyLab.Perm} (hu : KeyLab.InRank n u) (hv : KeyLab.InRank n v)
        (e : u = v) : KeyLab.keyH hu = KeyLab.keyH hv := by subst v; rfl
    exact aux _ _ (extend_restrict hz)
  rw [h]

end
end Staircase
