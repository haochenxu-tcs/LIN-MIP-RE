import Advance.PathDirectLocal

/-! # A transported occurrence is controlled by the *untransported*
site at the permuted location, up to the local repair error. -/
noncomputable section
set_option maxHeartbeats 280000
namespace LinearTest.Framing
open Equiv Filter ExpanderMass Expand Test Atom ChartsRecovery Draw BitGame BitGame.ExternalPorts
open scoped Classical Topology

theorem query_shift {r k p : ℕ} {O : Type} {P : Plan r k O} (S : P.Points p)
    (z : P.target.Ω) (i : Fin k) (W : Perm (Pt S.dim))
    (hW : W = (motion S (translate (P.step z i)))⁻¹) :
    shift (assignment S) (P.probe z).native.u i = W * atSite S (P.target.name z i) * W⁻¹ := by
  rw [hW,inv_inv,mul_assoc]
  change _ = (motion S ((P.probe z).internal i))⁻¹ *
    (atSite S (P.key z i,P.addressAt z i) * motion S ((P.probe z).internal i))
  rw [← sampler_motion,inv_mul_cancel_left]

section
variable {B X Y Ω : Type} [CommGroup B] [Fintype X] [Fintype Y] [Fintype Ω]
    {p : ℕ} [Fact p.Prime] {P : Patch Ω B p} {j : Fin P.size → Y} {f : Y → ZMod p}
    {V : B → Perm Y} {U : B → Perm X} {δ ε t : ℝ}
    {e : X ↪ Ω} {d : Y ↪ Ω} {R W J : Perm Ω} {u : MulAut B}

private theorem succeeded {a b c : ℝ} (hc : c ≤ b + ε + ε) (hb : b ≤ t + 2*a) :
    c ≤ (t + ε + ε) + 2*a := by linarith

theorem occurrence_pass (h : Models P j f V δ ε)
    (he : ∀ i, P.link i = d (j i)) (hb : ∀ b : B, b * b = 1)
    (hs : Path.Sites e d W U (fun b => V (u b)) t) (ha : J = W * R * W⁻¹) (b : B) :
    (native P J (u b) : ℝ) / P.size ≤
      (t + ε + ε) + 2 * Path.siteError e R (U b) := by
  rw [ha]
  exact succeeded (h.native_bound d he _ _ (hb _)) (hs R b)

omit [Fintype Ω] in
theorem occurrence_fail (h : Models P j f V δ ε) (ht : 0 ≤ t) (hε : 0 ≤ ε) (b : B)
    (J : Perm Ω) (e : X ↪ Ω) (R : Perm Ω) (U : Perm X) :
    (native P J b : ℝ) / P.size ≤ 1 + (t + ε + ε) + 2 * Path.siteError e R U := by
  refine (native_le_one P J b h.size).trans (le_add_of_le_of_nonneg
    (le_add_of_nonneg_right (add_nonneg (add_nonneg ht hε) hε)) ?_)
  exact mul_nonneg (by norm_num) (density_nonneg _)
end
end LinearTest.Framing
