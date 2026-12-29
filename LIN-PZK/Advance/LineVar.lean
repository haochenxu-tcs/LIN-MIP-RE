import Advance.LineBits

/-! # The same repaired shifts approximate varying finite bit labels -/
noncomputable section
namespace LinearTest.Path.Network
open Equiv Filter ExpanderMass PanelRepair Expand Hon.FiniteImage Test Atom
open scoped Classical Topology
set_option maxHeartbeats 450000
set_option synthInstance.maxSize 4096

variable {Γ I D J : Type} [Group Γ] [Fintype I] [Fintype J] {a : I → Γ} {h : ℝ}
    {X : ℕ → Type} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] {l : Filter ℕ}
    {T : Tower a h X l} {δ η : ℕ → ℝ} {U : ∀ i, D → Perm (X i)}
    (N : Network T U δ) (hG : Regulated N.G η) (z : ∀ i, J → Perm (X i))
    {r : ℕ → ℕ} {ε : ℕ → ℝ} (R : N.Sheet hG z r ε)

theorem bits_close (he : ∀ i, 0 < ε i) (ht : Tendsto ε atTop (𝓝 0))
    (hr : Tendsto r atTop l) (hg : Represents N.G z) (j : ℕ → J) :
    Tendsto (fun i => Hamming.d (Store.move (T.S (r i)) (R i) (z (r i) (j i)))
      (Halo.assemble (N.embed hG z R i) (fun A => (R i A).act) (Store.separate _ (R i))
        (fun A => N.G.mark z (r i) A (j i)))) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  refine ⟨fun t ht => Eventually.of_forall fun _ => ht.trans_le (Hamming.invariant.nonneg _ _),?_⟩
  intro t hp
  exact (eventually_all.mpr fun k => (N.bit_close hG z R he ht hr hg k).eventually_lt_const hp).mono
    fun i hi => hi (j i)

end LinearTest.Path.Network
