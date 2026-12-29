import Advance.PacketAddresses

/-!
# Cell labels for arbitrary external addresses

The arity of the dummy family is independent of the number of external
letters used after the readout. An address specifies a bit and either no
translation or an arbitrary element of the finite reduction group. Labels
are fixed for the entire address space before any query is selected.
-/

noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 650000
namespace PZK.DummyAddress

open LinearTest LinearTest.Hon LinearTest.Hon.FiniteImage
open Filter ExpanderMass Expand Equiv Decomp ChartsRecovery Atom
open Generate Draw Test Words BitGame Parity Finset Path
open Expand.Stage BitGame.ExternalPorts
open scoped Classical Topology BigOperators Matrix
attribute [local irreducible] System.time System.span
attribute [local instance high] LinearTest.Path.Network.pointDecEq

variable {r k p : ℕ} [Fact p.Prime] {J O : Type} [Fintype J]
    {σ : J → Shape r} {P : Relators r J (H r p J)} {C : Lift.Laws (directionMap r p J)}
    {B : Family r k O J} {S : ∀ i, ((concrete k p σ P C).pad B i).Points p} {η : ℝ}
    (M : Scheme σ P C B S η)

abbrev Addr (n : ℕ) := J × Option (GroupAt (M.plan n).m)

def external (n : ℕ) : Option (GroupAt (M.plan n).m) → Perm (Pt (S (M.φ n)).dim)
  | none => 1
  | some g => (S (M.φ n)).external g

def move (n : ℕ) (b : Addr M n) : Perm (Pt (S (M.φ n)).dim) :=
  (external M n b.2 * onBit σ P C B S (M.φ n) b.1 * (external M n b.2)⁻¹)⁻¹

abbrev Labels :=
  ∀ n j, Addr M n → (M.D n).cnt j → Packet.Model (M.D n).K j

def site (L : Labels M) (n : ℕ) (j : Packet.Sorts (M.D n).K)
    (b : Addr M n) (x : (M.D n).cnt j) : ℝ :=
  Path.siteError (Function.Embedding.subtype (· ∈ x.1.val.val.val))
    (move M n b) (M.localMove n j x (L n j b x))

def fee (L : Labels M) (n : ℕ) (b : Addr M n) : ℝ :=
  ∑ j, (M.D n).wgt j * (𝔼 x : (M.D n).cnt j, site M L n j b x)

theorem fee_nn (L : Labels M) (n : ℕ) (b : Addr M n) : 0 ≤ fee M L n b :=
  sum_nonneg fun j _ => mul_nonneg ((M.valid M.wired.some n).nn j)
    (expect_nonneg fun _ _ => density_nonneg _)

variable {m : ℕ} {ε : ℕ → ℝ} (R : M.Sheets m ε)

abbrev moved (n : ℕ) (b : Addr M (n+m)) : Perm (M.Universe R n) :=
  Store.move (M.stage (n+m)) (R n) (move M (n+m) b)

/-- Every sequence of group elements, including sequences that alternate
between the identity convention and the external operation, is covered. -/
theorem address_fixed {ℓ : ℕ}
    {Q : Plan.Presentation.MatrixData ((concrete k p σ P C).pad B) p} {d : ℕ → ℝ}
    (hs : ((concrete k p σ P C).presentation B ℓ).Readout Q atTop S d)
    (he : ∀ i, 0 < ε i) (ht : Tendsto ε atTop (𝓝 0)) (b : ∀ n, Addr M (n+m)) :
    ∃ D : ∀ n, Matrix (M.Universe R n) (M.Universe R n) ℂ,
      (∀ n, D n ∈ M.N.algebraAt M.reg (onBit σ P C B S) R n) ∧
      Tendsto (fun n => Internal.delta (pointColumns (moved M R n (b n))) (D n)^2)
        atTop (𝓝 0) := by
  haveI : ∀ i, Nonempty (Pt (S i).dim) := by
    intro i
    apply Fintype.card_pos_iff.mp
    have h := hs.positive i
    unfold Atom.N at h
    exact_mod_cast h
  let z := onBit σ P C B S
  let j : ℕ → J := fun n => (b n).1
  let g := fun n => (b n).2.getD 1
  let s := M.N.markedUnit M.reg z R j
  have hr := M.strict.tendsto_atTop.comp (tendsto_add_atTop_nat m)
  obtain ⟨D,hD,hc⟩ := external_fixed σ P C B ℓ hs M.N M.reg z R he ht hr s
    (fun i => (M.N.marked_sign M.reg z R j i).2)
    (fun i => (M.N.marked_sign M.reg z R j i).1) g
  exact M.N.address_packet M.reg z R ht hr he M.represents j
    (fun n => external M (n+m) (b n).2)
    (fun n => (S (M.φ (n+m))).external (g n))
    (fun n => move M (n+m) (b n)) (fun _ => rfl)
    (fun n => by dsimp [g]; cases (b n).2 <;> simp [external]) D hD hc

end PZK.DummyAddress
