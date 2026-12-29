import Advance.TransSignal
import Recovery.FrMotion
/-! Finite chart on the actual points of the original experiment.
The estimates include exact conditional coverage and all native bit
shifts, with one common error bound across every active component. -/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 550000
namespace LinearTest.Hon.FiniteImage
open Filter ExpanderMass Expand Equiv Decomp ChartsRecovery Atom
open Generate Draw Test Words BitGame Parity Finset
open scoped Classical Topology BigOperators
attribute [local irreducible] System.time System.span

structure Packet (J Ω : Type) (p : ℕ) [Fact p.Prime] where
  A : Type
  comm : CommGroup A
  fin : Fintype A
  patch : Patch Ω A p
  label : J → A

attribute [instance] Packet.comm Packet.fin

namespace Packet
variable {J Ω : Type} [Fintype J] [Fintype Ω] {p : ℕ} [Fact p.Prime]
    (K : Packet J Ω p)

def shift (V : J → Perm Ω) (j : J) : ℝ :=
  (Character.ham (V j ∘ K.patch.link) (K.patch.link ∘ K.patch.τ (K.label j)):ℝ) / K.patch.size

structure Good (U : Set Ω) (f : Ω → ZMod p) (V : J → Perm Ω) (c t : ℝ) : Prop where
  square : ∀ a : K.A, a*a = 1
  size : 0 < K.patch.size
  distance : c*K.patch.size ≤ K.patch.d
  inv : Character.Invariant (Character.pull _ K.patch.τ) K.patch.code
  minimum : Character.Minimum K.patch.code K.patch.d
  member : K.patch.g ∈ K.patch.code
  signal : K.patch.g ≠ 0
  inside : ∀ i, K.patch.link i ∈ U
  cover : ∀ z, (𝔼 i, if K.patch.link i = z then (1:ℝ) else 0) ≤
    if z ∈ U then 8/(Fintype.card ↥U:ℝ) else 0
  color : repair K.patch f ≤ t
  bits : ∀ j, K.shift V j ≤ t
  separate : (Framing.overlap K.patch : ℝ) / K.patch.size ≤ t

theorem Good.mono {K : Packet J Ω p} {U f V c t t'}
    (h : K.Good U f V c t) (he : t ≤ t') : K.Good U f V c t' :=
  { h with color := h.color.trans he, bits := fun j => (h.bits j).trans he,
           separate := h.separate.trans he }

end Packet

theorem cofinal_all {I : ℕ → Type} (H : ∀ n, I n → Prop)
    (hs : ∀ f : ℕ → ℕ, Tendsto f atTop atTop → ∀ A : ∀ n, I (f n),
      ∃ n, H (f n) (A n)) : ∀ᶠ n in atTop, ∀ i, H n i := by
  by_contra hn
  rw [eventually_atTop] at hn
  push_neg at hn
  choose f hf A ha using hn
  obtain ⟨n,ht⟩ := hs f (tendsto_atTop_mono hf tendsto_id) A
  exact ha n ht

end LinearTest.Hon.FiniteImage
