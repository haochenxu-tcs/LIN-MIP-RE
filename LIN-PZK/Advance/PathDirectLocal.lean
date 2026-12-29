import Advance.MaskCell
import Advance.AcrossSites
import Advance.PathBack
import Advance.PathDirectAccess

/-! # Site errors for a query along a traced component path

The shift approximation is uniform in the chosen label. The two errors
come from comparing densities on the patch and on the old cell and
from replacing the repaired shift by the old action. -/
noncomputable section
set_option maxHeartbeats 280000
namespace LinearTest
open Equiv Filter ExpanderMass Expand Hon.FiniteImage Test Atom ChartsRecovery Framing
open scoped Classical Topology
namespace BitGame
variable {X Ω B : Type} [Fintype X] [Fintype Ω] [CommGroup B] {p : ℕ} [Fact p.Prime]
    {ε δ : ℝ} {P : Patch Ω B p} {j : Fin P.size → X} {f : X → ZMod p}
    {V : B → Perm X} (h : Models P j f V δ ε)

include h in
theorem Models.native_bound (e : X ↪ Ω) (he : ∀ i, P.link i = e (j i))
    (R : Perm Ω) (b : B) (hb : b * b = 1) :
    (native P R b : ℝ) / P.size ≤ Path.siteError e R (V b) + ε + ε := by
  rw [Framing.native,inv_eq_of_mul_eq_one_right hb,show P.link = e ∘ j from funext he]
  exact h.shift_transfer (W:=fun _ => R) e (a:=b) (t:=Path.siteError e R (V b)) le_rfl

omit [Fintype Ω] in
theorem native_le_one (P : Patch Ω B p) (R : Perm Ω) (b : B) (hp : 0 < P.size) :
    (native P R b : ℝ) / P.size ≤ 1 := by
  letI : Nonempty (Fin P.size) := Fin.pos_iff_nonempty.mp hp
  rw [Framing.native,fraction_eq]
  exact density_le_one _

end BitGame

namespace Path.Network
variable {Γ I D K : Type} [Group Γ] [Fintype I] {a : I → Γ} {h : ℝ}
    {X : ℕ → Type} [∀ i, Fintype (X i)] {l : Filter ℕ}
    {T : Tower a h X l} {δ : ℕ → ℝ} {U : ∀ i, D → Perm (X i)}
    (N : Network T U δ)

def SitePath (i : ℕ) (ι : K → D) (w : W K) (t : ℝ) : Prop :=
  ∀ {Q R : Type} [CommGroup R] (Y : K → Perm Q)
    (c : Q → (T.S i).Cell) (e : ∀ x, N.basis i (c x) R) (x : Q),
    Trace (T.S i) (U i) (δ i) ι Y c w x →
    Sites (Function.Embedding.subtype (· ∈ (c (read Y w x)).val))
      (Function.Embedding.subtype (· ∈ (c x).val))
      (execute U (rename ι w) i)
      (fun b => N.actCenter i (c (read Y w x)) ((e (read Y w x)).symm b))
      (fun b => N.actCenter i (c x) ((e x).symm (back Y (N.connect i ι Y c e) w x b))) t

theorem site_path [l.IsCountablyGenerated] (ι : K → D) (w : W K) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ i in l, N.SitePath i ι w t := by
  filter_upwards [N.site_costs (rename ι w) ht, N.theta_iso (rename ι w), N.back_path ι w]
    with i hs hi hb
  intro Q R inst Y c e x hx V b
  let y := read Y w x
  have he : (e x).symm (back Y (N.connect i ι Y c e) w x b) =
      N.theta i (rename ι w) (c y) (c x) ((e y).symm b) := by
    apply (e x).injective
    rw [MulEquiv.apply_symm_apply,hb Y c e x hx,
      ← N.twist_apply (e y) (e x) (hi _ _ hx.chain), MulEquiv.apply_symm_apply]
  dsimp only
  rw [he]
  exact (hs _ _ hx.chain).1 V ((e y).symm b)

end Path.Network
end LinearTest
