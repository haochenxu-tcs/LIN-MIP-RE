import Advance.LineVar
import Advance.LineWord
import Advance.UnitConjugate

/-! The actual enlarged shifts of a varying sequence of bit names.
The output includes inverse conjugation and the offset-zero convention. -/
noncomputable section
namespace LinearTest.Path.Network
open Equiv Filter Finset ExpanderMass PanelRepair Expand Hon.FiniteImage Test Atom ChartsRecovery Matrix
open scoped Classical Topology Matrix
set_option maxHeartbeats 240000
set_option synthInstance.maxSize 4096

variable {Γ I D J : Type} [Group Γ] [Fintype I] {a : I → Γ} {h : ℝ}
    {X : ℕ → Type} [∀ i, Fintype (X i)] {l : Filter ℕ}
    {T : Tower a h X l} {δ η : ℕ → ℝ} {U : ∀ i, D → Perm (X i)}
    (N : Network T U δ) (hG : Regulated N.G η) (z : ∀ i, J → Perm (X i))
    {r : ℕ → ℕ} {ε : ℕ → ℝ} (R : N.Sheet hG z r ε)
    (ht : Tendsto ε atTop (𝓝 0)) (hr : Tendsto r atTop l)


variable [Fintype J] [∀ i, Nonempty (X i)]

abbrev markedPerm (j : ℕ → J) (i : ℕ) : Perm (N.Extended hG z R i) :=
  Halo.assemble (N.embed hG z R i) (fun A => (R i A).act) (Store.separate _ (R i))
    (fun A => N.G.mark z (r i) A (j i))

abbrev markedUnit (j : ℕ → J) (i : ℕ) : unitaryGroup (N.Extended hG z R i) ℂ :=
  pointUnitary (N.markedPerm hG z R j i)

theorem marked_sign (j : ℕ → J) (i : ℕ) :
    (N.markedUnit hG z R j i).val.IsHermitian ∧
    (N.markedUnit hG z R j i).val ∈ N.algebraAt hG z R i := by
  have hs := Halo.assemble_sign (N.embed hG z R i) (Store.separate _ (R i))
    (fun A => (R i A).act) (fun A => N.G.mark z (r i) A (j i)) (fun _ => twoSquare _)
  exact ⟨hs.1,hs.2.2⟩

include ht hr in
theorem address_packet (he : ∀ i, 0 < ε i) (hz : Represents N.G z)
    (j : ℕ → J) (U₀ V Y : ∀ i, Perm (X (r i)))
    (hY : ∀ i, Y i = (U₀ i * z (r i) (j i) * (U₀ i)⁻¹)⁻¹)
    (hu : ∀ i, U₀ i = 1 ∨ U₀ i = V i)
    (M : ∀ i, Matrix (N.Extended hG z R i) (N.Extended hG z R i) ℂ)
    (hm : ∀ i, M i ∈ N.algebraAt hG z R i)
    (hm' : Tendsto (fun i => Internal.delta
        (pointUnitary (Store.move (T.S (r i)) (R i) (V i)) * N.markedUnit hG z R j i *
          (pointUnitary (Store.move (T.S (r i)) (R i) (V i)))⁻¹).val (M i)^2)
        atTop (𝓝 0)) :
    ∃ D : ∀ i, Matrix (N.Extended hG z R i) (N.Extended hG z R i) ℂ,
      (∀ i, D i ∈ N.algebraAt hG z R i) ∧
      Tendsto (fun i => Internal.delta
        (pointColumns (Store.move (T.S (r i)) (R i) (Y i))) (D i)^2) atTop (𝓝 0) := by
  have hp := N.bits_close hG z R he ht hr hz j
  have ht' := (hp.const_mul 4).add (hm'.const_mul 2)
  rw [mul_zero,mul_zero,add_zero] at ht'
  choose D hD hd using fun i => conjugate_packet (N.algebraAt hG z R i)
    (N.algebraAt_closed hG z R i)
    (Halo.moveHom (Halo.Pieces (fun A => (R i A).e)))
    (U₀ i) (V i) (z (r i) (j i)) (Y i) (hY i) (hu i) (N.markedPerm hG z R j i)
    (N.marked_sign hG z R j i).2 (M i) (hm i)
  exact ⟨D,hD,squeeze_zero (fun _ => sq_nonneg _) hd ht'⟩

end LinearTest.Path.Network
