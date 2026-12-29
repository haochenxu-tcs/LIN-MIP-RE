import Advance.AcrossSignal
import Advance.AcrossAmbient
import Advance.UnitAssemble

/-! # The paired bit controls realize the same shift labels on the entire ambient space -/
noncomputable section
namespace LinearTest.Path
open Equiv Filter ExpanderMass PanelRepair Expand Hon.FiniteImage Test Atom
open scoped Classical Topology
set_option maxHeartbeats 450000
set_option synthInstance.maxSize 4096

namespace Halo
variable {Z I : Type} [Fintype Z] [Nonempty Z] [Fintype I]
  {B : I → Type} [∀ i, Fintype (B i)] [∀ i, Nonempty (B i)]
  {L : I → Type} [∀ i, Group (L i)] [∀ i, Fintype (L i)]
  (e : ∀ i, B i ↪ Z) (he : Separate e) (P : ∀ i, Free (L i) (B i))

theorem assemble_bound (V : Perm Z) (a : ∀ i, L i) {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ i, density {y | ¬V (e i y) = e i ((P i).act (a i) y)} ≤ t) :
    Hamming.d V (assemble e P he a) ≤ density (missing e) + t := by
  let A := {z | ∃ i, z ∈ e i '' {y | ¬V (e i y) = e i ((P i).act (a i) y)}}
  have hb : density A ≤ t := budget e he ht _ h _ (fun _ hz => hz)
  unfold Hamming.d
  refine (density_union_bound ?_).trans (add_le_add le_rfl hb)
  intro z hz
  by_cases h : ∃ i, z ∈ Set.range (e i)
  · obtain ⟨i,y,rfl⟩ := h
    right
    refine ⟨i,y,?_,rfl⟩
    change V (e i y) ≠ assemble e P he a (e i y) at hz
    rwa [assemble_at] at hz
  · exact Or.inl (fun i hi => h ⟨i,hi⟩)
end Halo

namespace Network
variable {Γ I D J : Type} [Group Γ] [Fintype I] {a : I → Γ} {h : ℝ}
    {X : ℕ → Type} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] {l : Filter ℕ}
    {T : Tower a h X l} {δ η : ℕ → ℝ} {U : ∀ i, D → Perm (X i)}
    (N : Network T U δ) (hG : Regulated N.G η) (z : ∀ i, J → Perm (X i))
    {r : ℕ → ℕ} {ε : ℕ → ℝ} (R : N.Sheet hG z r ε)

private theorem transfer {Z : Type} {α β : Fintype Z} {s : Set Z} {t : ℝ}
    (h : @density Z α s < t/2) : @density Z β s + t/2 < t := by
  rw [Subsingleton.elim β α]
  exact (add_lt_add_right h (t/2)).trans_eq (add_halves t)

theorem bit_close (he : ∀ i, 0 < ε i) (ht : Tendsto ε atTop (𝓝 0))
    (hr : Tendsto r atTop l) (hg : Represents N.G z) (j : J) :
    Tendsto (fun i => Hamming.d (Store.move (T.S (r i)) (R i) (z (r i) j))
      (Halo.assemble (N.embed hG z R i) (fun A => (R i A).act) (Store.separate _ (R i))
        (fun A => N.G.mark z (r i) A j))) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  refine ⟨fun t ht => Eventually.of_forall fun _ => ht.trans_le (Hamming.invariant.nonneg _ _),?_⟩
  intro t hp
  have hb := half_pos hp
  have hm := (N.ambient hG z R he ht hr).2
  filter_upwards [N.repaired_bits hG z R ht hr hg j hb, hm.eventually_lt_const hb] with i hi hm'
  haveI : ∀ A, Nonempty ↥(R i A).Y := fun A => (R i A).ne.to_subtype
  haveI : Nonempty (N.Extended hG z R i) :=
    ⟨Store.old _ (R i) (Classical.arbitrary (X (r i)))⟩
  refine lt_of_le_of_lt (Halo.assemble_bound (N.embed hG z R i) (Store.separate _ (R i))
    (fun A => (R i A).act) _ _ hb.le (fun A => (hi A).le)) ?_
  exact transfer hm'

end Network
end LinearTest.Path
