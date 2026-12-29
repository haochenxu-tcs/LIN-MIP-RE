import Advance.UnitArrive
import Advance.UnitMode
import Advance.AcrossGlobal

/-! Modal central labels on the actual repaired ambient set of a network.
All words use the same family of free actions and the same maxima. -/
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


abbrev matchedSources (i : ℕ) (w : W D) :=
  sources (T:=T) (U:=U) (δ:=δ) (r i) w

abbrev target (i : ℕ) (w : W D) :=
  arrive (T:=T) (U:=U) (δ:=δ) (r i) w

abbrev centralArrow (i : ℕ) (w : W D) (A : (T.S (r i)).Cell) :=
  N.theta (r i) w A (target (T:=T) (U:=U) (δ:=δ) (r:=r) i w A)

abbrev shiftsIn (i : ℕ) := Halo.shifts (N.embed hG z R i) (fun A => (R i A).act)

abbrev modeIn (i : ℕ) (V : N.Extended hG z R i → N.Extended hG z R i) :=
  Halo.mode (N.embed hG z R i) (fun A => (R i A).act) V

abbrev packetIn (i : ℕ) (c : ∀ A, twoCenter (N.G.L (r i) A).H → ℂ) :=
  Halo.packet (N.embed hG z R i) (fun A => (R i A).act) c

theorem packetIn_columns (i : ℕ) (c : ∀ A, twoCenter (N.G.L (r i) A).H → ℂ) :
    columnShifts (fun A => N.embed hG z R i A) (N.shiftsIn hG z R i)
      (N.packetIn hG z R i c) :=
  Halo.packet_columns _ (Store.separate _ _) _ _

include ht hr in
theorem modal_edges (w : W D) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ i in atTop, Halo.edgeSmall (N.embed hG z R i) (fun A => (R i A).act)
      (matchedSources (T:=T) (U:=U) (δ:=δ) (r:=r) i w)
      (target (T:=T) (U:=U) (δ:=δ) (r:=r) i w)
      (N.centralArrow (r:=r) i w) (N.step hG z R w i) b := by
  filter_upwards [N.global_error hG z R ht hr w hb] with i hi
  intro A hA x
  let B := arrive (T:=T) (U:=U) (δ:=δ) (r i) w A
  obtain ⟨φ,hφ,hp⟩ := hi A B (arrives _ _ _ hA)
  have hh : N.theta (r i) w A B x = φ x := by
    have hm : N.arrow (r i) w A B x.val ∈ twoCenter (N.G.L (r i) B).H := by
      rw [← hφ]
      exact (φ x).property
    apply Subtype.ext
    simp only [theta,restriction,dif_pos hm,hφ]
  have hx := hp x
  rw [← hh] at hx
  exact hx.le

end LinearTest.Path.Network
