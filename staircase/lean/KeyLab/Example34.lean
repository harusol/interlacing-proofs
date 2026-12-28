import KeyLab.Permutations
import KeyLab.Numerator

namespace KeyLab
open Finset Polynomial

def rev (n : ℕ) : Perm where
  toFun j := if j < n then n-1-j else j
  invFun j := if j < n then n-1-j else j
  left_inv j := by dsimp only; split_ifs <;> omega
  right_inv j := by dsimp only; split_ifs <;> omega

lemma rev_lt {n j : ℕ} (h : j < n) : rev n j = n-1-j := if_pos h

lemma rev_rank (n : ℕ) : InRank n (rev n) := fun _ hj => if_neg (not_lt_of_ge hj)

def indexPairs (n : ℕ) : Finset (ℕ × ℕ) :=
  (range n).offDiag.filter (fun p => p.1 < p.2)

theorem indexPairs_card (n : ℕ) : (indexPairs n).card = (n*n-n)/2 := by
  have h := card_filter_add_card_filter_not (s := (range n).offDiag) (fun p => p.1 < p.2)
  have h' : ((range n).offDiag.filter (fun p => ¬ p.1 < p.2)).card =
      (indexPairs n).card := by
    refine card_equiv (Equiv.prodComm _ _) ?_
    rintro ⟨x,y⟩
    simp only [indexPairs, mem_filter, mem_offDiag, mem_range, Equiv.prodComm_apply, Prod.swap_prod_mk]
    omega
  rw [h', offDiag_card, card_range] at h
  unfold indexPairs at *
  omega

/-- Length after composing on the left with the longest element. -/
theorem rev_count {n : ℕ} {w : Perm} (hw : InRank n w) :
    invCount n (w.trans (rev n)) + invCount n w = (n*n-n)/2 := by
  let f := fun p : ℕ × ℕ => w p.1 < w p.2
  have h₁ : invSet n (w.trans (rev n)) = (indexPairs n).filter f := by
    ext ⟨x,y⟩
    simp only [invSet, mem_filter, mem_product, mem_range, Equiv.trans_apply, indexPairs,
      mem_offDiag, f]
    by_cases h : x < n ∧ y < n
    · rw [rev_lt (hw.lt h.1), rev_lt (hw.lt h.2)]
      have := hw.lt h.1
      have := hw.lt h.2
      omega
    omega
  have h₂ : invSet n w = (indexPairs n).filter (fun p => ¬ f p) := by
    ext ⟨x,y⟩
    simp only [invSet, mem_filter, mem_product, mem_range, indexPairs, mem_offDiag, f]
    have := w.injective.eq_iff (a := x) (b := y)
    omega
  rw [invCount, invCount, h₁, h₂, card_filter_add_card_filter_not, indexPairs_card]

def oneLine (n : ℕ) (w : Perm) := (List.range n).map (fun j => w j + 1)

namespace Example34

/-- Starting with v = id₄ ⊕ 45312 ⊕ id₂₅, set w = w₀ v and u = s₂₇ w.
Inside Lean the letters are zero-based. oneLine converts to one-based values. -/
def a : Word := [6,5,4,6,5,7,6,5]
def w := (perm a).trans (rev 34)
def u := left 26 w

theorem w_values : oneLine 34 w =
    [34,33,32,31,27,26,28,30,29,25,24,23,22,21,20,19,18,
     17,16,15,14,13,12,11,10,9,8,7,6,5,4,3,2,1] := by decide +kernel

theorem u_values : oneLine 34 u =
    [34,33,32,31,28,26,27,30,29,25,24,23,22,21,20,19,18,
     17,16,15,14,13,12,11,10,9,8,7,6,5,4,3,2,1] := by decide +kernel

theorem valid_a : Valid 34 a := by simp [Valid, a]
theorem reduced_a : Reduced a := by
  simp only [a, Reduced, Ascent]
  decide +kernel

theorem w_rank : InRank 34 w := by
  intro j hj
  rw [w, Equiv.trans_apply, valid_a.inRank j hj, rev_rank _ j hj]

theorem asc : Ascent 26 w := by unfold Ascent; decide +kernel

theorem cover : LeftCover 34 w u := ⟨w_rank, 26, by decide, asc, rfl⟩

theorem w_length : invCount 34 w = 553 := by
  have h := rev_count valid_a.inRank
  rw [(reduced_iff valid_a).mp reduced_a] at h
  rw [show (34*34-34)/2 = 553 + a.length by decide +kernel] at h
  rw [Nat.add_right_cancel_iff] at h
  unfold w
  exact h

theorem u_length : invCount 34 u = 554 := by rw [cover.count, w_length]

/-- Quoted signed evaluations, verified as numerical inputs here. -/
def lower : Triple := ⟨
  925881083002824741,
  34175300410408030375891754994511042684143381223571767138239824514971538293466124543610089046472686781150512255248899002127329686797349074681855046517033231089863674420086702080000,
  10237906536790370515462302984591977890489112587764216555370881025768574024296132836538204444310997191626289742176484732787403090489552082660445073739549357615258501785340983852471288771425801641443052823367008025184655428136900919666399548906450612100093443038798466439824371⟩

def upper : Triple := ⟨
  730803395496337371,
  26956871786911797175984604317582218068360394031803449961497958166860534610281764698959347519548921721130202943223712723805512039076925043863227193786262185785027088766650632110080,
  9745953370399190564757485043242682293736539693694915889184698009112986119177123530933064945003582946560762143686852322134032508001020855646891300854940343251144650850094754024512663444041035695832279582654005851364843477314986652983443967549370055159588162403242542110257645⟩

def delta : ℤ :=
  827308088565611256089787910309884246257261585233147598516398686459670514678467245038931243920726625541739386025819210640537068153146206743958673905468606888243380160298438112311922426345579638160838316802585697826549557110063421442836879776335070908191445756651318376882719371964501000614755403574403348238836848047048671213718561523657218064169237671418794315734363434146923144492792447567

theorem gap_eq : gap lower upper = delta := by decide +kernel

theorem gap_pos : 0 < gap lower upper := by rw [gap_eq]; decide +kernel

/-- Conditional form. The remaining hypotheses concern the polynomials Y and Z,
not their generating numerators or their roots. -/
theorem conditional {Y Z : ℝ[X]} (hy : Y.natDegree = invCount 34 w)
    (hz : Z.natDegree = invCount 34 u)
    (hv : Values Y (invCount 34 w) lower) (hw : Values Z (invCount 34 u) upper) :
    ¬ InterlacesUp (H Y) (H Z) := by
  rw [w_length] at hy hv
  rw [u_length] at hz hw
  exact not_interlaces_of_values (by decide : 3 ≤ 553) hy hz hv hw gap_pos

end Example34
end KeyLab
