import LinearTest.InternalPresentation
import LinearTest.TestPresentation

/-! # A sampled presentation gives the L² input to P L.2

All relator assumptions concern the sampler. Multiplicativity and the
fixed-space identification are conclusions. Property (T) of the group
presented by the chosen relations is an explicit hypothesis.
-/
noncomputable section
namespace LinearTest
open Matrix Filter Words Atom
open scoped Matrix Topology
attribute [local instance] Matrix.frobeniusNormedAddCommGroup

namespace Internal
variable {J : Type} {X : ℕ → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    {U : Ultrafilter ℕ} {u : J → ∀ i, unitaryGroup (X i) ℂ} {P : Equations J}

theorem conjMap_fixed_iff (v : ∀ i, unitaryGroup (X i) ℂ) (A : Seq U X) :
    conjMap U v (A : Space U X) = (A : Space U X) ↔
    Tendsto (fun i => ‖(v i).val * A.val i - A.val i * (v i).val‖ /
      Real.sqrt (Fintype.card (X i) : ℝ)) (U : Filter ℕ) (𝓝 0) := by
  rw [conjMap_coe,coe_eq_iff]
  have he (i : ℕ) : ‖(conjSeq v A).val i - A.val i‖ =
      ‖(v i).val * A.val i - A.val i * (v i).val‖ := by
    rw [← Adjoint.norm_vec]
    exact Adjoint.norm_move (v i) (A.val i)
  simp_rw [he]

theorem Solves.fixed (h : Solves (U : Filter ℕ) u P)
    (hu : (U : Filter ℕ) ≤ atTop) :
    (RelativeT.fixed (action h.multiplicative) ⊤ : Set (Space U X)) =
      closure (commutant U u) := by
  rw [fixed_eq_closure h.multiplicative hu (PresentedGroup.closure_range_of (relators P))]
  refine congrArg (fun A : Set (Space U X) => closure A) ?_
  have he (A : Seq U X) (j : J) :
      conjMap U ((realize u P ∘ PresentedGroup.of) j) (A : Space U X) =
        conjMap U (u j) (A : Space U X) := h.conjugation j _
  ext x
  simp only [commutant,Set.mem_setOf_eq,← conjMap_fixed_iff,he]

theorem Solves.energy [Fintype J] (h : Solves (U : Filter ℕ) u P)
    (hT : RelativeT.Property (Presented P) ⊤) :
    ∃ k : ℝ, 0 < k ∧ ∀ x : Space U X,
      k^2 / (4 * Fintype.card J) * ‖x - project (action h.multiplicative) x‖^2 ≤
        (1 / (4 * Fintype.card J)) * ∑ j, ‖conjMap U (u j) x - x‖^2 := by
  letI : Countable (Presented P) := countable_presented P
  simpa only [h.conjugation] using lazy_energy h.multiplicative hT
    (PresentedGroup.closure_range_of (relators P))

end Internal

namespace Test
open Internal Parity
variable {I : ℕ → Type} {t : ℕ → ℕ} {J : Type} {p : ℕ} [Fact p.Prime]
  {v : ∀ i, Bits (t i) → Test (I i)} {y : ∀ i, I i} {g : J → ∀ i, I i}
  {P : Equations J}

def Presents (v : ∀ i, Bits (t i) → Test (I i)) (g : J → ∀ i, I i)
    (P : Equations J) : Prop :=
  ∀ r ∈ P, Covered v (fun i => rename (fun j => g j i) r.1)
    (fun i => rename (fun j => g j i) r.2)

theorem Presents.solves (h : Presents v g P) (R : ∀ i, ReflectSL.Native (I i) p)
    (ha : Tendsto (fun i => ReflectSL.error (R i) (fun z => compile p (y i) (v i z))) atTop (𝓝 0))
    {l : Filter ℕ} (hl : l ≤ atTop) :
    letI : ∀ i, Fintype (R i).n := fun i => (R i).finite
    letI : ∀ i, DecidableEq (R i).n := fun i => (R i).decEq
    Solves l (fun j i => ReflectSL.unitary (R i) (g j i)) P := by
  letI : ∀ i, Fintype (R i).n := fun i => (R i).finite
  letI : ∀ i, DecidableEq (R i).n := fun i => (R i).decEq
  intro r hr
  simpa only [rename_eval] using (fixed_error_limit v y R ha (h r hr)).mono_left hl

theorem sampled_gap [∀ i, Fintype (I i)] [Fintype J]
    (hP : Presents v g P) (hT : RelativeT.Property (Presented P) ⊤)
    (p n L : ℕ) [Fact p.Prime] (hn : ∀ i z, Bounded n L (v i z))
    (B : ∀ i, Game.Strategy (game p n L (v i) (y i)))
    (hB : Tendsto (fun i => 1 - Game.score (B i)) atTop (𝓝 0)) :
    ∃ R : ∀ i, ReflectSL.Native (I i) p,
      Tendsto (fun i => ReflectSL.error (R i) (fun z => compile p (y i) (v i z)))
        atTop (𝓝 0) ∧
      letI : ∀ i, Fintype (R i).n := fun i => (R i).finite
      letI : ∀ i, DecidableEq (R i).n := fun i => (R i).decEq
      let u := fun j i => ReflectSL.unitary (R i) (g j i)
      ∀ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop →
        ∃ h : Multiplicative U (realize u P),
          (RelativeT.fixed (action h) ⊤ : Set (Space U (fun i => (R i).n))) =
            closure (commutant U u) ∧
          ∃ k : ℝ, 0 < k ∧ ∀ x : Space U (fun i => (R i).n),
            k^2 / (4 * Fintype.card J) * ‖x - project (action h) x‖^2 ≤
            (1 / (4 * Fintype.card J)) * ∑ j, ‖conjMap U (u j) x - x‖^2 := by
  obtain ⟨R,ha,_⟩ := sequence p n L v y hn B hB
  refine ⟨R,ha,?_⟩
  letI : ∀ i, Fintype (R i).n := fun i => (R i).finite
  letI : ∀ i, DecidableEq (R i).n := fun i => (R i).decEq
  intro u U hu
  have hs := hP.solves R ha hu
  exact ⟨hs.multiplicative,hs.fixed hu,hs.energy hT⟩

end Test
end LinearTest
