import DummyPosition
import DummyGuard
import DummyPoints

/-!
# Identification of a native occurrence with its translated address

An external group identity is treated as an actual letter whenever it
occurs in an indexed port. No multiplicativity of the point assignment
is required for this identity.
-/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
namespace PZK.Input.Index.Dummy
open LinearTest LinearTest.Hon LinearTest.Hon.FiniteImage
open Generate Draw Test BitGame
open scoped Classical
local instance : Fintype template.Token := template.finite_token
attribute [local irreducible] Hon.System.time Hon.System.span

variable {p : ℕ}

theorem point_assignment {E : Type} [Fintype E] (v : Instance) (A : Hon.System 8 0 J E)
    (T : (structural v A).Points p) :
    (pts v A T).point = Framing.assignment T := by
  funext a
  rcases a with _ | ((_ | _) | _) <;> rfl

theorem shifted_access {E : Type} [Fintype E] (v : Instance) (A : Hon.System 8 0 J E)
    (T : (structural v A).Points p) (z : (plan v).source.Ω)
    (i : Fin ((plan v).bit.ar z)) :
    BitGame.shift (pts v A T).point ((plan v).access z).native.u i =
      (Framing.motion T (Draw.translate ((plan v).target.off z i)))⁻¹ *
      DummyGuard.site T ((plan v).target.name z i) *
      Framing.motion T (Draw.translate ((plan v).target.off z i)) := by
  rw [point_assignment,mul_assoc]
  exact eq_inv_mul_iff_mul_eq.mpr (DummyGuard.translate_site T
    (Draw.translate ((plan v).target.off z i)) ((plan v).target.name z i).1
    ((plan v).target.name z i).2)

variable [Fact p.Prime] (w : ℕ → Instance)
    (P : Hon.Relators 8 J (H 8 p J)) (C : Hon.Lift.Laws (directionMap 8 p J))
    {S : ∀ i, ((concrete 0 p shapes P C).pad (book w) i).Points p}
    {η : ℝ} (M : Scheme shapes P C (book w) S η)

theorem shift_eq (n : ℕ) (z : (plan (w (M.φ n))).source.Ω)
    (i : Fin ((plan (w (M.φ n))).bit.ar z)) :
    BitGame.shift (pts (w (M.φ n)) (concrete 0 p shapes P C) (S (M.φ n))).point
      ((plan (w (M.φ n))).access z).native.u i =
    let b := (plan (w (M.φ n))).target.name z i
    DummyAddress.shifted M n (b.1,some b.2) ((plan (w (M.φ n))).target.off z i) :=
  shifted_access _ _ _ z i

end PZK.Input.Index.Dummy
