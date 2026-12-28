import Padding
import Rank29.Example
import Rank29.Continuation
import Rank29.LowerValue1
import Rank29.LowerValue2
import Rank29.LowerValue3
import Rank29.UpperValue1
import Rank29.UpperValue2
import Rank29.UpperValue3

/-!
Unconditional obstruction in rank 29. The six integers below are proved
from the original specialized keys by combining the sparse calculation with
the polynomial identity. The theorem also propagates to every larger rank.
-/
namespace KeyLab
noncomputable section

namespace Example29
open Sparse

def lower : Triple := ⟨
  76101693835881429496,
  9367552797516669019655200296300560981539681428617616896702776983545607009086606825613709120048090917421359173417882799966234402095104,
  779612843187445631987896190331602265754926071831155525581581591842983097316443012395563991241393903958254981838039488976712582201201063937060503062380655716390481943501583480100172719706984022535764179⟩

def upper : Triple := ⟨
  50070919028981880704,
  6162555379541666471929626862463459699607045373917561270960795016169474873974842771650276606649684564400967746300863247232518068371456,
  618197488128710938368058606450624164058710543013547175579461420278240334889380603918446661600564899334336536852377963653519549114427216373810061519640248412905411666107085235075284458992828323440628871⟩

def delta : ℤ :=
  57289638256660211459607398453576622759964895732454464008109794083972931643186393418335730685171534984238649814341963330669512603044482179121468259405655744652408726743585252148546929928893870603105245692025617502329422707092269678401093719324027557181036411396767145693108596104035411273242976438861824

theorem gap_eq : gap lower upper = delta := by decide +kernel
theorem gap_pos : 0 < gap lower upper := by rw [gap_eq]; decide +kernel

theorem w_certificate : Values (specPoly w_rank) 398 lower := by
  refine ⟨specPoly_neg_one _ (by rw [w_length]; decide), by decide +kernel, ?_, ?_, ?_⟩
  · apply certified w_rank (by decide : 15 ≤ 28) w_expansion
    rw [Lower.value1]
    decide +kernel
  · apply certified w_rank (by decide : 15 ≤ 28) w_expansion
    rw [Lower.value2]
    decide +kernel
  · apply certified w_rank (by decide : 15 ≤ 28) w_expansion
    rw [Lower.value3]
    decide +kernel

theorem u_certificate : Values (specPoly u_rank) 399 upper := by
  refine ⟨specPoly_neg_one _ (by rw [u_length]; decide), by decide +kernel, ?_, ?_, ?_⟩
  · apply certified u_rank (by decide : 15 ≤ 28) u_expansion
    rw [Upper.value1]
    decide +kernel
  · apply certified u_rank (by decide : 15 ≤ 28) u_expansion
    rw [Upper.value2]
    decide +kernel
  · apply certified u_rank (by decide : 15 ≤ 28) u_expansion
    rw [Upper.value3]
    decide +kernel

theorem w_degree : (specPoly w_rank).natDegree = 398 := (specPoly_degree w_rank).trans w_length
theorem u_degree : (specPoly u_rank).natDegree = 399 := (specPoly_degree u_rank).trans u_length

theorem w_top : Top 398 (keyH w_rank) lower := by
  rw [keyH, H, w_degree]
  exact top_of_values (by decide) w_degree.le w_certificate

theorem u_top : Top 399 (keyH u_rank) upper := by
  rw [keyH, H, u_degree]
  exact top_of_values (by decide) u_degree.le u_certificate

theorem w_numerator_degree : (keyH w_rank).natDegree = 397 := w_top.1
theorem u_numerator_degree : (keyH u_rank).natDegree = 398 := u_top.1

theorem not_interlaces_up : ¬ InterlacesUp (keyH w_rank) (keyH u_rank) :=
  not_interlaces_of_gap (by decide : 3 ≤ 398) w_top u_top gap_pos

theorem counterexample :
    LeftCover 29 w u ∧ invCount 29 w = 398 ∧ invCount 29 u = 399 ∧
    (keyH w_rank).natDegree = 397 ∧ (keyH u_rank).natDegree = 398 ∧
    ¬ InterlacesUp (keyH w_rank) (keyH u_rank) :=
  ⟨cover,w_length,u_length,w_numerator_degree,u_numerator_degree,not_interlaces_up⟩

theorem at_rank : CounterAt 29 398 := by
  refine ⟨w,u,w_rank,u_rank,cover,w_length,u_length,?_,u_numerator_degree,not_interlaces_up⟩
  rw [w_numerator_degree]

end Example29

/-- Every rank at least 29 has such a cover, with these same degrees. -/
theorem examples_ge_29 (n : ℕ) (hn : 29 ≤ n) : CounterAt n 398 :=
  Example29.at_rank.weaken hn

end
end KeyLab
