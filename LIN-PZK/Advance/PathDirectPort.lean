import Advance.PathDirectPacket
import Advance.ControlSelection
import Advance.LineReduction

/-! # Sequencewise approximation of addressed operators suffices.
The alphabet and the arity need not be positive. In the empty-query
case the measured site cost is identically zero. -/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 125000
set_option Elab.async false
namespace LinearTest.Hon.FiniteImage
open Filter ExpanderMass Expand Equiv Decomp ChartsRecovery Atom
open Generate Draw Test Words BitGame Parity Finset
open scoped Classical Topology BigOperators
attribute [local irreducible] System.time System.span

namespace Scheme
open Expand.Stage
variable {r k p : ℕ} [Fact p.Prime] {J O : Type} [Fintype J]
    {σ : J → Shape r} {P : Relators r J (H r p J)} {C : Lift.Laws (directionMap r p J)}
    {B : Family r k O J} {S : ∀ i, ((concrete k p σ P C).pad B i).Points p} {η : ℝ}
    (M : Scheme σ P C B S η)

open BitGame.ExternalPorts
open Path
attribute [local instance high] LinearTest.Path.Network.pointDecEq
variable [∀ i, Nonempty (Pt (S i).dim)] {m : ℕ} {ε : ℕ → ℝ} (R : M.Sheets m ε)

private theorem in_shift {Z I : Type} [Fintype I] [Fintype Z] [DecidableEq Z]
    {X L : I → Type} [∀ i, Fintype (X i)] [∀ i, Group (L i)] [∀ i, Fintype (L i)]
    {e : ∀ i, X i ↪ Z} {P : ∀ i, PanelRepair.Free (L i) (X i)}
    {D : Matrix Z Z ℂ} (hD : D ∈ Path.shiftAlgebra e P) :
    Path.InShifts e P D := hD

omit [∀ i, Nonempty (Pt (S i).dim)] in
theorem admissible_of_mem (n : ℕ) (D : Matrix (M.Universe R n) (M.Universe R n) ℂ)
    (hD : D ∈ M.N.algebraAt M.reg (onBit σ P C B S) R n) : M.Admissible R n D := by
  unfold Admissible
  convert in_shift hD using 1

private theorem empty_weight {I Z : Type} [Fintype I] [Fintype Z]
    {X : I → Type} [∀ i, Fintype (X i)] {k : ℕ} [IsEmpty (Fin k)]
    (μ : I → ℝ) (f : ∀ i, Z → X i → Fin k → ℝ) :
    weighted μ (fun i => 𝔼 z, 𝔼 x, ∑ a, f i z x a) = 0 := by
  simp [weighted]

theorem site_per_port (he : ∀ n, 0 < ε n) (hε : Tendsto ε atTop (𝓝 0))
    (hs : ∀ b : ∀ n, M.Ports (n+m), ∃ D : ∀ n, Matrix (M.Universe R n) (M.Universe R n) ℂ,
      (∀ n, D n ∈ M.N.algebraAt M.reg (onBit σ P C B S) R n) ∧
      Tendsto (fun n => Internal.delta (pointColumns (M.addrMove R n (b n))) (D n)^2)
        atTop (𝓝 0)) :
    ∃ L : M.Labels, Tendsto (M.siteMean L) atTop (𝓝 0) := by
  by_cases hk : 0 < k
  · haveI : ∀ n, Nonempty (M.Ports (n+m)) := fun n =>
      ⟨(M.plan (n+m)).target.name (fun _ => false,(fun _ => false,fun _ => false)) ⟨0,hk⟩⟩
    obtain ⟨D,hD,hclose⟩ := select_slots
      (X:=fun n => Matrix (M.Universe R n) (M.Universe R n) ℂ)
      (B:=fun n => M.Ports (n+m)) (Ω:=fun n => (M.plan (n+m)).target.Ω) (k:=k)
      (fun n D => D ∈ M.N.algebraAt M.reg (onBit σ P C B S) R n)
      (fun n b D => Internal.delta (pointColumns (M.addrMove R n b)) D)
      (fun n z i => (M.plan (n+m)).target.name z i) hs
    exact M.site_matrices R he hε D
      (fun n z i => M.admissible_of_mem R n (D n z i) (hD n z i)) hclose
  · haveI : IsEmpty (Fin k) := ⟨fun i => hk (Nat.zero_lt_of_lt i.isLt)⟩
    let L : M.Labels := fun _ _ _ _ => 1
    refine ⟨L,?_⟩
    have hh : M.siteMean L = fun _ => 0 := by
      funext n
      exact empty_weight (X := (M.D n).cnt) (k:=k) (Z := (M.plan n).target.Ω)
        (M.D n).wgt (fun j z x i => M.site L n j ((M.plan n).target.name z i) x)
    rw [hh]
    exact tendsto_const_nhds

end Scheme
end LinearTest.Hon.FiniteImage
