import Recovery.Choices

/-! A second sufficient criterion, allowing the geometric argument
to use ordinary subsequences and the algebraic argument to exploit
uniform improvement. Neither remaining premise mentions the game value. -/
noncomputable section
namespace LinearTest.Recovery
open Filter Finset Draw Draw.Plan Draw.Plan.Presentation Framing ChartsRecovery Table8
open scoped Classical Topology Matrix
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 320000
attribute [local irreducible] Hon.System.time Hon.System.span

variable {r k L p : ℕ} {O : Type} [Fact p.Prime] {P : ℕ → Plan r k O}
  (D : Presentation P L) [Fintype D.K]

def MatrixStep (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (e : ℕ → ℕ) (R : MatrixData (P ∘ e) p), (D.along e).small R →
    (∀ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop → Improving (D.along e) R U) →
    letI : ∀ i, Fintype (R i).n := fun i => (R i).finite
    letI : ∀ i, DecidableEq (R i).n := fun i => (R i).decEq
    ∃ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop ∧
      ∃ Z : ∀ i, Subalgebra ℂ (Matrix (R i).n (R i).n ℂ),
        (∀ i, Internal.starClosed (Z i)) ∧
        Frame.Represents (U : Filter ℕ) Z ((D.along e).unitary R)

theorem matrix_step {E : Internal.Equations D.K} (he : covered D E)
    (ht : RelativeT.Property (Internal.Presented E) ⊤)
    (h : Approximate D p) : MatrixStep D p :=
  fun e R hr _ => subalgebras D he ht h e R hr

def ThinCharts (V : O → Shape r) (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (e : ℕ → ℕ) (R : MatrixData (P ∘ e) p), (D.along e).small R →
    ∀ (U : Ultrafilter ℕ), (U : Filter ℕ) ≤ atTop →
    ∀ (S : ∀ i, (P (e i)).Points p) (d : ℕ → ℝ),
      (D.along e).Readout R (U : Filter ℕ) S d →
      ∃ c : ℕ → ℕ → ℝ, (∀ j, Tendsto (c j) (U : Filter ℕ) (𝓝 0)) ∧
        ∀ φ : ℕ → ℕ, StrictMono φ → (∀ j, Tendsto (c j ∘ φ) atTop (𝓝 0)) →
          ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
            BudgetAt ((P ∘ e) ∘ φ ∘ ψ) V (fun n => S (φ (ψ n))) atTop

theorem exclusion {V : O → Shape r} (hm : MatrixStep D p) (ht : ThinCharts D V p) :
    ¬ Failure D V p := by
  rintro ⟨e,R,hr,h⟩
  letI : ∀ i, Fintype (R i).n := fun i => (R i).finite
  letI : ∀ i, DecidableEq (R i).n := fun i => (R i).decEq
  obtain ⟨U,hu,Z,hZ,hf⟩ := hm e R hr (fun u h' => (h u h').1)
  obtain ⟨S,d,hs,hp⟩ := (h U hu).2 Z hZ hf
  obtain ⟨c,hc,hsel⟩ := ht e R hr U hu S d hs
  obtain ⟨φ,hφ,hl,hbad⟩ := hp c hc
  obtain ⟨ψ,hψ,hb⟩ := hsel φ hφ hl
  exact hbad ψ hψ hb

variable (W : Universal) (p : ℕ) [Fact p.Prime]
    (R : Lists W p) (C : OuterLists W p) (Z : Relations W p)

def Algebras : Prop :=
  letI : Fintype (checks W p R C Z).K := inferInstanceAs (Fintype (Hon.Slot (Ix W p)))
  MatrixStep (checks W p R C Z) p

theorem thin_gap (h2 : (2 : ZMod p) ≠ 0)
    (hz : RelativeT.Property (Internal.Presented (Hon.equations Z)) ⊤)
    (ha : Algebras W p R C Z) (ht : ThinCharts (checks W p R C Z) layout p) :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧
      (∀ i, ¬ halts i → Game.value (family W p R C Z i) ≤ s) ∧
      Compiles (family W p R C Z) s ∧
      ∀ i, (∃ z, Certificate W i z) ↔ s < Game.value (family W p R C Z i) := by
  letI : Fintype (checks W p R C Z).K := inferInstanceAs (Fintype (Hon.Slot (Ix W p)))
  have h := (alternative W p R C Z h2 hz).resolve_right
    (exclusion (checks W p R C Z) ha ht)
  obtain ⟨s,h0,h1,hn⟩ := h
  have hyes := fun i => (complete W p R C Z h2 i).2
  refine ⟨s,h0,h1,hn,preprocess _ _ (fun i => (complete W p R C Z h2 i).1) hyes hn,?_⟩
  intro i
  rw [← witness_iff]
  constructor
  · intro hi
    exact h1.trans_eq (Game.attained_value (hyes i hi)).symm
  · intro hi
    exact by_contra fun hno => (not_lt.mpr (hn i hno)) hi

end LinearTest.Recovery
