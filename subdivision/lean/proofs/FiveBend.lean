import FiveRows

namespace Five
open Matrix Spline

def turn (u v r s : Row) : ℚ :=
  (u.a-v.a)*(s.b-r.b) - (v.b-u.b)*(r.a-s.a)

theorem det_of_turn {u v w : Row} {F : ℚ}
    (hu : u.mass = F) (hv : v.mass = F) (hw : w.mass = F) :
    triple u v w = F * turn u v v w := by
  unfold Row.mass at *
  unfold triple turn
  rw [show u.z = F-2*u.a-2*u.b by linarith, show v.z = F-2*v.a-2*v.b by linarith,
      show w.z = F-2*w.a-2*w.b by linarith]
  ring

def panel (a r c : Row) : Fin 5 → Row := ![a,r,c,r.flip,a.flip]

theorem all_pairs {a r c : Row} (h0 : Pos a) (h1 : Pos r) (h2 : Pos c)
    (p01 : Pair a r) (p12 : Pair r c) (he : c.flip = c) :
    ∀ i j, i < j → Pair (panel a r c i) (panel a r c j) := by
  have h3 := h1.flip
  have h4 := h0.flip
  have p23 : Pair c r.flip := he ▸ p12.flip
  have p34 := p01.flip
  have p02 := p01.trans p12 h0 h1 h2
  have p03 := p02.trans p23 h0 h2 h3
  have p04 := p03.trans p34 h0 h3 h4
  have p13 := p12.trans p23 h1 h2 h3
  have p14 := p13.trans p34 h1 h3 h4
  have p24 := p23.trans p34 h2 h3 h4
  intro i j hij
  fin_cases i <;> fin_cases j <;> first
    | exact False.elim ((by decide : ¬ _ ) hij)
    | exact p01
    | exact p02
    | exact p03
    | exact p04
    | exact p12
    | exact p13
    | exact p14
    | exact p23
    | exact p24
    | exact p34

set_option maxHeartbeats 1000000 in
theorem all_turns (a r c : Row)
    (b01 : 0 ≤ turn a r r c) (b02 : 0 ≤ turn a r c r.flip)
    (b03 : 0 ≤ turn a r r.flip a.flip) (b12 : 0 ≤ turn r c c r.flip)
    (b13 : 0 ≤ turn r c r.flip a.flip) (b23 : 0 ≤ turn c r.flip r.flip a.flip) :
    ∀ i j k, i < j → j < k →
      0 ≤ turn (panel a r c i) (panel a r c j) (panel a r c j) (panel a r c k) := by
  have t012 := b01
  have t013 : 0 ≤ turn a r r r.flip := by
    unfold turn at *
    linarith only [b01, b02]
  have t014 : 0 ≤ turn a r r a.flip := by
    unfold turn at *
    linarith only [b01, b02, b03]
  have t023 : 0 ≤ turn a c c r.flip := by
    unfold turn at *
    linarith only [b02, b12]
  have t024 : 0 ≤ turn a c c a.flip := by
    unfold turn at *
    linarith only [b02, b03, b12, b13]
  have t034 : 0 ≤ turn a r.flip r.flip a.flip := by
    unfold turn at *
    linarith only [b03, b13, b23]
  have t123 := b12
  have t124 : 0 ≤ turn r c c a.flip := by
    unfold turn at *
    linarith only [b12, b13]
  have t134 : 0 ≤ turn r r.flip r.flip a.flip := by
    unfold turn at *
    linarith only [b13, b23]
  have t234 := b23
  intro i j k hij hjk
  fin_cases i <;> fin_cases j <;> first
    | exact False.elim ((by decide : ¬ _) hij)
    | fin_cases k <;> first
      | exact False.elim ((by decide : ¬ _) hjk)
      | exact t012
      | exact t013
      | exact t014
      | exact t023
      | exact t024
      | exact t034
      | exact t123
      | exact t124
      | exact t134
      | exact t234

end Five
