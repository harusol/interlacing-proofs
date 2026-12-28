import FiniteKey.Definitions
import KeyLab.Counterexample
import Mathlib.Data.List.OfFn

/-!
Equivalence of the finite indexed inequalities with a recursive list
formulation. Neither direction assumes that roots are distinct.
-/
namespace Staircase
noncomputable section
open Polynomial

variable {d : ℕ} {f g : Polynomial ℝ}

lemma indexed_sandwich (a : Fin d → ℝ) (b : Fin (d+1) → ℝ) :
    KeyLab.Sandwich (List.ofFn a) (b 0) (List.ofFn fun i : Fin d => b i.succ) ↔
      ∀ i, b i.castSucc ≤ a i ∧ a i ≤ b i.succ := by
  induction d with
  | zero =>
    constructor
    · exact fun _ i => Fin.elim0 i
    intro _
    simp only [List.ofFn_zero]
    exact KeyLab.Sandwich.nil _
  | succ d ih =>
    rw [List.ofFn_succ (f := a),List.ofFn_succ (f := fun i : Fin (d+1) => b i.succ)]
    constructor
    · intro h
      cases h with
      | step h₁ h₂ h₃ =>
        intro i
        cases i using Fin.cases with
        | zero => exact ⟨h₁,h₂⟩
        | succ i => exact (ih (fun j => a j.succ) (fun j => b j.succ)).mp h₃ i
    intro h
    exact .step (h 0).1 (h 0).2
      ((ih (fun j => a j.succ) (fun j => b j.succ)).mpr fun j => h j.succ)

lemma ListsRoots.splits {a : Fin d → ℝ} (h : ListsRoots f a) (hd : f.natDegree = d) :
    f.Splits := by
  apply splits_iff_card_roots.mpr
  rw [hd,h,Multiset.coe_card,List.length_ofFn]

lemma list_length {l : List ℝ} (h : (l : Multiset ℝ) = f.roots) (hs : f.Splits)
    (hd : f.natDegree = d) : l.length = d := by
  rw [← Multiset.coe_card,h,splits_iff_card_roots.mp hs,hd]

lemma enumerate {l : List ℝ} (h : l.length = d) :
    ∃ a : Fin d → ℝ, List.ofFn a = l := by
  subst d
  exact ⟨l.get,List.ofFn_get l⟩

lemma gap_iff (hf : f.natDegree = d) (hg : g.natDegree = d+1) :
    (∃ (a : Fin d → ℝ) (b : Fin (d+1) → ℝ), ListsRoots f a ∧ ListsRoots g b ∧
      ∀ i, b i.castSucc ≤ a i ∧ a i ≤ b i.succ) ↔ KeyLab.InterlacesUp f g := by
  constructor
  · rintro ⟨a,b,ha,hb,h⟩
    refine ⟨ha.splits hf,hb.splits hg,List.ofFn a,b 0,
      List.ofFn (fun i : Fin d => b i.succ),ha.symm,?_,(indexed_sandwich a b).mpr h⟩
    rw [← List.ofFn_succ]
    exact hb.symm
  rintro ⟨hs,ht,u,x,v,hu,hv,h⟩
  obtain ⟨a,ea⟩ := enumerate (list_length hu hs hf)
  obtain ⟨b,eb⟩ := enumerate (list_length hv ht hg)
  refine ⟨a,b,by rw [ListsRoots,ea,hu],by rw [ListsRoots,eb,hv],?_⟩
  rw [← indexed_sandwich,ea]
  rw [List.ofFn_succ] at eb
  rw [(List.cons.inj eb).1,(List.cons.inj eb).2]
  exact h

inductive Paired : List ℝ → List ℝ → Prop where
  | nil : Paired [] []
  | step {x y : ℝ} {u v : List ℝ} (hle : x ≤ y) (hs : KeyLab.Sandwich u y v) :
      Paired (x::u) (y::v)

lemma indexed_pair (a b : Fin d → ℝ) :
    Paired (List.ofFn a) (List.ofFn b) ↔
      (∀ i, a i ≤ b i) ∧ (∀ i : Letter d, b (lo i) ≤ a (hi i)) := by
  cases d with
  | zero =>
    simp only [List.ofFn_zero]
    exact ⟨fun _ => ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩,fun _ => Paired.nil⟩
  | succ d =>
    rw [List.ofFn_succ (f := a),List.ofFn_succ (f := b)]
    constructor
    · intro h
      cases h with
      | step h₁ h₂ =>
        have h := (indexed_sandwich (fun i : Fin d => a i.succ) b).mp h₂
        refine ⟨?_,fun i => (h i).1⟩
        intro i
        cases i using Fin.cases with
        | zero => exact h₁
        | succ i => exact (h i).2
    rintro ⟨h,k⟩
    exact .step (h 0) ((indexed_sandwich (fun i : Fin d => a i.succ) b).mpr
      (fun i => ⟨k i,h i.succ⟩))

lemma equal_iff (hf : f.natDegree = d) (hg : g.natDegree = d) :
    (∃ a b : Fin d → ℝ, ListsRoots f a ∧ ListsRoots g b ∧
      (∀ i, a i ≤ b i) ∧ (∀ i : Letter d, b (lo i) ≤ a (hi i))) ↔
      KeyLab.InterlacesSame f g := by
  constructor
  · rintro ⟨a,b,ha,hb,h⟩
    refine ⟨ha.splits hf,hb.splits hg,?_⟩
    have aux {u v : List ℝ} (hs : Paired u v) (hu : f.roots = (u : Multiset ℝ))
        (hv : g.roots = (v : Multiset ℝ)) :
        f.roots = 0 ∧ g.roots = 0 ∨
          ∃ (x y : ℝ) (u v : List ℝ), x ≤ y ∧
            ((x::u : List ℝ) : Multiset ℝ) = f.roots ∧
            ((y::v : List ℝ) : Multiset ℝ) = g.roots ∧ KeyLab.Sandwich u y v := by
      cases hs with
      | nil => exact .inl ⟨hu,hv⟩
      | step h' h'' => exact .inr ⟨_,_,_,_,h',hu.symm,hv.symm,h''⟩
    exact aux ((indexed_pair a b).mpr h) ha hb
  rintro ⟨hs,ht,h⟩
  obtain ⟨u,v,hu,hv,hp⟩ : ∃ u v : List ℝ, (u : Multiset ℝ) = f.roots ∧
      (v : Multiset ℝ) = g.roots ∧ Paired u v := by
    rcases h with ⟨hx,hy⟩ | ⟨x,y,u,v,hxy,hx,hy,hs'⟩
    · exact ⟨[],[],hx.symm,hy.symm,.nil⟩
    exact ⟨x::u,y::v,hx,hy,.step hxy hs'⟩
  obtain ⟨a,ea⟩ := enumerate (list_length hu hs hf)
  obtain ⟨b,eb⟩ := enumerate (list_length hv ht hg)
  exact ⟨a,b,by rw [ListsRoots,ea,hu],by rw [ListsRoots,eb,hv],
    (indexed_pair a b).mp (by rwa [ea,eb])⟩

theorem interlaces_iff (f g : Polynomial ℝ) :
    Interlaces f g ↔ KeyLab.Interlaces f g := by
  constructor
  · rintro (⟨h,q⟩ | ⟨h,q⟩)
    · exact .inl ⟨h.symm,(gap_iff rfl h).mp q⟩
    exact .inr ⟨h.symm,(equal_iff rfl h).mp q⟩
  rintro (⟨h,q⟩ | ⟨h,q⟩)
  · exact .inl ⟨h.symm,(gap_iff rfl h.symm).mpr q⟩
  exact .inr ⟨h.symm,(equal_iff rfl h.symm).mpr q⟩

end
end Staircase
