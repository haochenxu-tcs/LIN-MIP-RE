import Advance.LineOld
import Advance.ControlAnchor

/-! # All the external multiplication laws on a single subsequence of the literal readout. -/
noncomputable section
namespace LinearTest.Draw.Plan.Presentation
open Filter Atom Finset Path
open scoped Classical Topology BigOperators
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 450000

variable {r k p L : ℕ} [Fact p.Prime] {O : Type} {P : ℕ → Plan r k O}
    {D : Presentation P L} {l : Filter ℕ} {R : MatrixData P p}
    {S : ∀ i, (P i).Points p} {d : ℕ → ℝ}
    (hs : D.Readout R l S d)

include hs in
theorem Readout.defect_external (i : ℕ) (a : GroupAt (P i).m) :
    permutationDefect (S i).external a ≤ 45*(d i)^2 := by
  apply expect_le univ_nonempty
  intro b _
  rw [Hamming.invariant.symm, ← disagreement_d]
  exact hs.product i a b

include hs in
theorem Readout.external_laws {u : ℕ → ℕ} (hu : Tendsto u atTop l) :
    Tendsto (fun i => 𝔼 a, permutationDefect (S (u i)).external a) atTop (𝓝 0) ∧
    (∀ g : ∀ i, GroupAt (P (u i)).m,
      Tendsto (fun i => permutationDefect (S (u i)).external (g i)) atTop (𝓝 0)) ∧
    (∀ ν : ∀ i, GroupAt (P (u i)).m → ℝ, (∀ i g, 0 ≤ ν i g) → (∀ i, ∑ g, ν i g = 1) →
      Tendsto (fun i => ∑ g, ν i g * permutationDefect (S (u i)).external g) atTop (𝓝 0)) := by
  have hb : Tendsto (fun i => 45*(d (u i))^2) atTop (𝓝 0) := by
    simpa [Function.comp_def] using ((hs.decay.comp hu).pow 2).const_mul 45
  have hn (i : ℕ) (a : GroupAt (P i).m) : 0 ≤ permutationDefect (S i).external a :=
    expect_nonneg fun _ _ => Hamming.invariant.nonneg _ _
  refine ⟨squeeze_zero (fun _ => expect_nonneg fun _ _ => hn _ _)
    (fun _ => expect_le univ_nonempty fun _ _ => hs.defect_external _ _) hb,
    fun g => squeeze_zero (fun _ => hn _ _) (fun _ => hs.defect_external _ _) hb,?_⟩
  intro ν hν h1
  refine squeeze_zero (fun i => sum_nonneg fun g _ => mul_nonneg (hν i g) (hn _ _)) ?_ hb
  intro i
  calc
    _ ≤ ∑ g, ν i g * (45*(d (u i))^2) :=
      sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (hs.defect_external _ _) (hν i g)
    _ = _ := by rw [← sum_mul,h1,one_mul]

end LinearTest.Draw.Plan.Presentation
