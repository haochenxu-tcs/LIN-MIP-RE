import Recovery.TimeMask
import Recovery.TimeGame
import LinearTest.DrawPlan

/-! # Connecting binary labels and the actual full plan to the timed compiler -/
noncomputable section
namespace LinearTest.Time
open Parity Game Finset
open scoped BigOperators

variable {r k L : ℕ} {O : Type} (P : Draw.Plan r k O)

namespace Probe

theorem plan_projection (v : Draw.Parameters P.m P.t) (w : Bits k) (d : ℕ) :
    Encode.translate (lamp _ d) (Draw.run P.H (P.probe v).native w) =
      render P.H (P.ports v) w (P.accept v w)
        (fun s => letter (s.elim 0 (Draw.site P.E
          (Draw.address P.m v.1) (Draw.address P.m v.2.1))) d) := by
  unfold Draw.Plan.probe Draw.query
  rw [projected]
  congr 1
  funext s
  cases s <;> simp [Draw.siteAt,Draw.locate,Draw.tape,Equiv.apply_symm_apply]

theorem plan_mask {A : Type} [Finite A] (v : Draw.Parameters P.m P.t)
    (h : ∀ i, ((P.ports v) i).1.length ≤ L) (e a b : Program A Bool)
    (s : Program A (Bits k)) (test : Program A Bool) (x : Bus A P.m) (i : Fin P.m)
    (he : e.run x = P.E) (ha : a.run x = Draw.address P.m v.1)
    (hb : b.run x = Draw.address P.m v.2.1) (ht : test.eval P.m x i = P.accept v (s.eval P.m x i)) :
    Encode.unbox ((mask P.H (P.ports v) h e a b s test).eval P.m x i) =
      Encode.translate (lamp _ i.val) (Draw.run P.H (P.probe v).native (s.eval P.m x i)) := by
  rw [mask_ok,plan_projection,he,ha,hb,ht]

end Probe

namespace Encode

abbrev fullWidth := Draw.length P.m + (P.m+(P.m+Draw.suffix P.t k)) + 1

variable (p : ℕ) [Fact p.Prime]

def alphabet : P.Alphabet ↪ Bus (P.Native ⊕ Cell) (span p (fullWidth P)) :=
  layout _ P.pos (by unfold span fullWidth; omega)

theorem span_eq : span p (fullWidth P) = 39*P.m + 2*P.t + k + 14 + slots p := by
  rw [fullWidth,Draw.Plan.length_full]
  unfold span
  omega

theorem full_score (name : Draw.Gamma → P.Native) (v : P.Base) (y : P.Alphabet)
    {F : Finset (Fin r → ℤ)} (hF : P.Fixed F) (hL : Draw.width F ≤ L)
    (hv : ∀ z, Test.Bounded k (2*L+3) (v z))
    (S : Strategy (Test.game p k (2*L+3) (P.full name v) y)) :
    (𝔼 x : tape p (fullWidth P) k (2*L+3), 𝔼 c,
      interpreted p (alphabet P p) (P.full name v) y S ((ordered p _ _).symm x)
        (output p (alphabet P p) (P.full name v) y (P.full_bounded name v hF hL hv) x) c) =
      score S :=
  converted_score p (alphabet P p) _ _ _ S

theorem full_cost (L : ℕ) :
    (conversion p (P.Native ⊕ Cell) k (2*L+3) (WordGame.bits (cap p k (2*L+3)))).time
      (span p (fullWidth P)) = 4*(39*P.m + 2*P.t + k + 15 + slots p) := by
  rw [conversion_time,span_eq]
  omega

end Encode
end LinearTest.Time
