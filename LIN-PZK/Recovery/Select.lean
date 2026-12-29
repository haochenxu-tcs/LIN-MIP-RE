import Recovery.TUpgrade
import Recovery.Direct
import Recovery.Verified
import Recovery.THon
import Recovery.FromStrategies

/-! Choose a single finite list before choosing any machine, strategy
or input. The selected list works for all finite extensions of the
mandatory tests by true relations of the two displayed groups. -/
noncomputable section
namespace LinearTest.Recovery
attribute [local irreducible] Hon.System.time Hon.System.span
set_option synthInstance.maxSize 4096
open Draw Draw.Plan Draw.Plan.Presentation Filter Table8 Finset
open scoped Classical Topology Matrix
set_option maxHeartbeats 350000

variable (W : Universal) (p : ℕ) [Fact p.Prime]

/-- The universal finite equations are selected before either of the
two optional finite lists. The final implication isolates the two
outstanding recovery problems. -/
theorem select_tests (h2 : (2 : ZMod p) ≠ 0) :
    ∃ Z : Relations W p, RelativeT.Property (Internal.Presented (Hon.equations Z)) ⊤ ∧
      ∀ (R : Lists W p) (C : OuterLists W p),
        covered (checks W p R C Z) (Hon.equations Z) ∧
        (∀ i, Game.ArityFour (family W p R C Z i)) ∧
        (∀ i, halts i → Game.attained (family W p R C Z i)) ∧
        (FixedApproximate W p R C Z → Charts (checks W p R C Z) layout p →
          ∃ s : ℝ, 0 < s ∧ s < 1 ∧
            (∀ i, ¬ halts i → Game.value (family W p R C Z i) ≤ s) ∧
            Compiles (family W p R C Z) s) := by
  obtain ⟨Z,hZ⟩ := finite_tag (Ix W p)
  refine ⟨Z,hZ,fun R C => ⟨reads_relations W p R C Z,fun i =>
    (complete W p R C Z h2 i).1,fun i => (complete W p R C Z h2 i).2,?_⟩⟩
  intro ha hl
  obtain ⟨s,h0,h1,_,_,hn,hc⟩ := criterion W p R C Z h2 hZ ha (measured W p R C Z hl)
  exact ⟨s,h0,h1,hn,hc⟩

/-- No matrix-rounding or point-geometry assumption. -/
theorem select_improvement (Z : Relations W p)
    (hZ : RelativeT.Property (Internal.Presented (Hon.equations Z)) ⊤) :
    ∀ (R : Lists W p) (C : OuterLists W p),
      let D := checks W p R C Z
      let P := (sys W (Dir W p) (Hon.install Z R) (Hon.Generate.required 8 p (Keys W) ∪ C)).pad
        (book W)
      letI : Fintype D.K := inferInstanceAs (Fintype (Hon.Slot (Ix W p)))
      ∀ (e : ℕ → ℕ) (B : ∀ i, Game.Strategy (family W p R C Z (e i))),
      Tendsto (fun i => 1 - Game.score (B i)) atTop (𝓝 0) →
      ∃ M : MatrixData (P ∘ e) p, (D.along e).small M ∧
        letI : ∀ i, Fintype (M i).n := fun i => (M i).finite
        letI : ∀ i, DecidableEq (M i).n := fun i => (M i).decEq
        ∀ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop →
        ∃ (κ : ℝ) (α : ℕ → ℝ) (Q : ∀ i, Matrix (M i).n (M i).n ℂ),
          0 < κ ∧ (∀ i, 0 < α i) ∧ Tendsto α (U : Filter ℕ) (𝓝 0) ∧
          ∀ i, Internal.Improvement.Improved (fun j => (D.along e).unitary M j i) κ (α i) (Q i) := by
  intro R C
  let A := sys W (Dir W p) (Hon.install Z R) (Hon.Generate.required 8 p (Keys W) ∪ C)
  let D := checks W p R C Z
  letI : Fintype D.K := inferInstanceAs (Fintype (Hon.Slot (Ix W p)))
  have hF : ∀ i, (A.pad (book W) i).Fixed (univ.image Table8.move) :=
    fun i => sampler_steps W.H i A.time (Hon.Aux 8 (Keys W) (Labels W p))
  exact improve_strategies D Kazhdan.sl3_property hF (A.le_span scale)
    (reads_relations W p R C Z) hZ

end LinearTest.Recovery
