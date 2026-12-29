import Advance.UnitChart
import Advance.UnitMean

/-! From mean approximation by a concrete free-shift packet and a tested
ambient conjugation rule to the exact central-label rule on all but
vanishing mass. The same labels are used for every law and fixed word. -/
noncomputable section
namespace LinearTest.Path.Network
open Equiv Filter Finset ExpanderMass PanelRepair Expand Hon.FiniteImage Test Atom ChartsRecovery Matrix
open scoped Classical Topology Matrix
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096

variable {Γ I D J : Type} [Group Γ] [Fintype I] {a : I → Γ} {h : ℝ}
    {X : ℕ → Type} [∀ i, Fintype (X i)] {l : Filter ℕ}
    {T : Tower a h X l} {δ η : ℕ → ℝ} {U : ∀ i, D → Perm (X i)}
    (N : Network T U δ) (hG : Regulated N.G η) (z : ∀ i, J → Perm (X i))
    {r : ℕ → ℕ} {ε : ℕ → ℝ} (R : N.Sheet hG z r ε)
    (ht : Tendsto ε atTop (𝓝 0)) (hr : Tendsto r atTop l)

variable {Q : ℕ → Type} [∀ i, Fintype (Q i)] (μ : ∀ i, Q i → ℝ)
    (V V' : ∀ i, Q i → N.Extended hG z R i → N.Extended hG z R i)
    (c c' : ∀ i, Q i → ∀ A, twoCenter (N.G.L (r i) A).H → ℂ)

def packetLoss (i : ℕ) : ℝ :=
  ∑ q, μ i q * Internal.delta (pointColumns (V i q)) (N.packetIn hG z R i (c i q))

def ambientLoss (w : W D) (i : ℕ) : ℝ :=
  ∑ q, μ i q * density {x | N.step hG z R w i (V i q x) ≠ V' i q (N.step hG z R w i x)}

def modalLoss (w : W D) (i : ℕ) : ℝ :=
  ∑ q, μ i q * Halo.badMass (N.embed hG z R i) (fun A => (R i A).act)
    (matchedSources (T:=T) (U:=U) (δ:=δ) (r:=r) i w)
    (target (T:=T) (U:=U) (δ:=δ) (r:=r) i w)
    (N.centralArrow (r:=r) i w) (V i q) (V' i q)

variable [∀ i, Nonempty (X i)]
include ht hr

theorem modal_transport (w : W D) (hμ : ∀ i q, 0 ≤ μ i q)
    (h1 : ∀ i, ∑ q, μ i q = 1)
    (hv : Tendsto (N.packetLoss hG z R μ V c) atTop (𝓝 0))
    (hv' : Tendsto (N.packetLoss hG z R μ V' c') atTop (𝓝 0))
    (hu : Tendsto (N.ambientLoss hG z R μ V V' w) atTop (𝓝 0)) :
    Tendsto (N.modalLoss hG z R μ V V' w) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro d hd
  have hd' := half_pos hd
  have hb := (((hv.const_add (d/2)).add hv').add hu)
  simp only [add_zero] at hb
  filter_upwards [N.modal_edges hG z R ht hr w hd',
    hb.eventually_lt_const (half_lt_self hd)] with i hi hh
  have hn : 0 ≤ N.modalLoss hG z R μ V V' w i :=
    sum_nonneg fun q _ => mul_nonneg (hμ i q) (Halo.badMass_nonneg _ _ _ _ _ _ _)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hn]
  apply lt_of_le_of_lt _ hh
  exact Halo.mode_law (N.embed hG z R i) (Store.separate _ _) (fun A => (R i A).act)
    _ _ _ _ hd'.le hi (V i) (V' i) _ _ (fun q => N.packetIn_columns hG z R i (c i q))
    (fun q => N.packetIn_columns hG z R i (c' i q)) (μ i) (hμ i) (h1 i)

end LinearTest.Path.Network
