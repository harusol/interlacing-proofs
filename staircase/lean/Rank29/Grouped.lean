import Rank29.Prefix
import Rank29.Format

namespace KeyLab.Sparse
noncomputable section
open Kernel

lemma fold_ordered {M : Type} [AddCommGroup M] (f : ℕ → M) (t : Tape) :
    fold f (ordered t) = lin f t := by
  change read f (tapeSum (fun h c => single c h) t) = _
  rw [tape_map (read f) (read_zero f) (read_add f)]
  simp only [read_single, lin]

lemma reordered {M : Type} [AddCommGroup M] (f : ℕ → M) {x y : Tape}
    (h : (ordered y == unpack x) = true) :
    lin f x = lin f y := by
  rw [← fold_ordered f y, eq_of_beq h, fold_unpack]

lemma lin_all {M : Type} [AddCommGroup M] (f : ℕ → M) (x : Bundle) :
    lin f x.all = (lin f x.a + lin f x.b) + (lin f x.c + lin f x.d) := rfl

theorem check4_step {n p i : ℕ} (hi : i+1 < n) (hp : 15 ≤ p) {x y : Bundle}
    (ok : check4 i x y) :
    T i (lin (atom n p) x.all) = lin (atom n p) y.all := by
  have ha (f g : Poly) : T i (f+g) = T i f + T i g := (Tmap i).map_add _ _
  rw [lin_all, lin_all, ha, ha, ha, verify_step hi hp ok.1, verify_step hi hp ok.2.1,
    verify_step hi hp ok.2.2.1, verify_step hi hp ok.2.2.2]

theorem extend {i : ℕ} {b : Word} {f g h : Poly} (he : Tact b f = g) (hs : T i g = h) :
    Tact (i::b) f = h := by rw [Tact_cons, he, hs]

end
end KeyLab.Sparse
