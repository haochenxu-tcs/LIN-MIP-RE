import DummyGuard
import DummyAddress

/-! Guard estimates for the external and untranslated branches. -/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 500000
namespace PZK.DummyAddress
open LinearTest LinearTest.Hon LinearTest.Hon.FiniteImage
open Filter ExpanderMass Expand Equiv Decomp ChartsRecovery Atom
open Generate Draw Test Words BitGame Parity Finset
open Expand.Stage BitGame.ExternalPorts
open scoped Classical Topology BigOperators Matrix
attribute [local irreducible] System.time System.span
attribute [local instance high] LinearTest.Path.Network.pointDecEq
variable {r k p : ℕ} [Fact p.Prime] {J O : Type} [Fintype J]
    {σ : J → Shape r} {P : Relators r J (H r p J)} {C : Lift.Laws (directionMap r p J)}
    {B : Family r k O J} {S : ∀ i, ((concrete k p σ P C).pad B i).Points p} {η : ℝ}
    (M : Scheme (k:=k) σ P C B S η)

theorem move_some (n : ℕ) (j : J) (g : GroupAt (M.plan n).m) :
    move M n (j,some g) = DummyGuard.site (S (M.φ n)) (B.e (M.φ n) j,g) := rfl

theorem move_none (n : ℕ) (j : J) :
    move M n (j,none) = (Framing.nativeBit (S (M.φ n)) (B.e (M.φ n) j))⁻¹ := by
  simp only [move,external,one_mul,inv_one,mul_one]
  rfl

def Guarded : Prop :=
  ∃ b : ℕ → ℝ, Tendsto b atTop (𝓝 0) ∧ ∀ n (z : Addr M n) t,
    Framing.gap (Framing.motion (S (M.φ n)) (guardWord (σ z.1) t)) (move M n z) ≤ b n

theorem guard_of_readout (ℓ : ℕ)
    {Q : Plan.Presentation.MatrixData ((concrete k p σ P C).pad B) p} {d : ℕ → ℝ}
    (hs : ((concrete k p σ P C).presentation B ℓ).Readout Q atTop S d) :
    Guarded M := by
  obtain ⟨b,hb0,hb,hb'⟩ := DummyGuard.concrete_guards B ℓ σ P C hs
  let f (i : ℕ) (a : J × Ground r) :=
    Framing.gap (word (orient (Framing.nativeMove (S i))) (guardWord (σ a.1) a.2))
      (Framing.nativeBit (S i) (B.e i a.1))
  have hf (a : J × Ground r) : Tendsto (fun i => f i a) atTop (𝓝 0) := by
    have hh := (concrete k p σ P C).word_limit B ℓ hs
      (Framing.has_guard σ P C a.1 a.2)
    simp only [Framing.comm_measure,rename_eval] at hh
    exact hh
  have ht : Tendsto (fun i => ∑ a, f i a) atTop (𝓝 0) := by
    simpa only [sum_const_zero] using tendsto_finset_sum univ (fun a _ => hf a)
  refine ⟨fun n => b (M.φ n) + ∑ a, f (M.φ n) a, ?_, ?_⟩
  · simpa using (hb.add ht).comp M.strict.tendsto_atTop
  intro n z t
  have hnn : ∀ a, 0 ≤ f (M.φ n) a := fun _ => Framing.gap_nonneg _ _
  rcases z with ⟨j,_|g⟩
  · rw [move_none]
    apply le_add_of_nonneg_of_le (hb0 _)
    apply le_trans _ (single_le_sum (f:=f (M.φ n)) (fun a _ => hnn a) (mem_univ (j,t)))
    change Framing.gap (word (orient (Framing.nativeMove (S (M.φ n)))) (guardWord (σ j) t))⁻¹ _ ≤ _
    rw [Framing.gap_inv, Framing.gap_reverse, Framing.gap_inv, Framing.gap_reverse]
  · rw [move_some]
    exact le_add_of_le_of_nonneg (hb' _ j g t) (sum_nonneg fun a _ => hnn a)

end PZK.DummyAddress
