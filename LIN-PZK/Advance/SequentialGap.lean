import Advance.Realize
/-! A uniform gap failure entails either a failure of the matrix step, or an
ordinary sequence of the very same games with simultaneous readouts and
no admissible geometry, even on any further subsequence. -/
noncomputable section
namespace LinearTest.Recovery
open Draw Draw.Plan Draw.Plan.Presentation Filter Finset Framing ChartsRecovery
open Test Words BitGame BitGame.ExternalPorts Parity Atom
open scoped Classical Topology Matrix BigOperators
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 410000
attribute [local irreducible] Hon.System.time Hon.System.span

variable {r k L p : ℕ} {O : Type} {P : ℕ → Plan r k O} (D : Presentation P L)

open Table8

variable [Fact p.Prime]

theorem readout_mono {R : MatrixData P p} {S : ∀ i, (P i).Points p} {d : ℕ → ℝ}
    (ha : HasAnchor D) (h : D.Readout R atTop S d) {ψ : ℕ → ℕ} (hψ : Tendsto ψ atTop atTop) :
    (D.along ψ).Readout (fun n => R (ψ n)) atTop (fun n => S (ψ n)) (d ∘ ψ) := by
  obtain ⟨c,hc,ht⟩ := realize D ha h
  exact ht ψ (fun i => (hc i).comp hψ)

def BadSequence (V : O → Shape r) (p : ℕ) [Fact p.Prime] : Prop :=
  ∃ (e : ℕ → ℕ) (R : MatrixData (P ∘ e) p) (S : ∀ n, (P (e n)).Points p) (d : ℕ → ℝ),
    (D.along e).small R ∧ (D.along e).Readout R atTop S d ∧
    PointData (D.along e) p S d ∧
    ∀ ψ : ℕ → ℕ, StrictMono ψ →
      (D.along (e ∘ ψ)).Readout (fun n => R (ψ n)) atTop (fun n => S (ψ n)) (d ∘ ψ) ∧
      ¬ BudgetAt (P ∘ (e ∘ ψ)) V (fun n => S (ψ n)) atTop

theorem sequential_failure [Fintype D.K] {V : O → Shape r}
    (ha : HasAnchor D) (hm : MatrixStep D p) (hf : Failure D V p) :
    BadSequence D V p := by
  obtain ⟨e,R,hr,h⟩ := hf
  letI : ∀ i, Fintype (R i).n := fun i => (R i).finite
  letI : ∀ i, DecidableEq (R i).n := fun i => (R i).decEq
  obtain ⟨U,hu,Z,hZ,hf⟩ := hm e R hr (fun u h' => (h u h').1)
  obtain ⟨S,d,hs,hp⟩ := (h U hu).2 Z hZ hf
  obtain ⟨c,hc,hsel⟩ := realize (D.along e) (anchor_along D ha e) hs
  obtain ⟨φ,hφ,hl,hbad⟩ := hp c hc
  have hx := hsel φ hl
  have hb := anchor_along D ha (e ∘ φ)
  refine ⟨e ∘ φ,fun n => R (φ n),fun n => S (φ n),d ∘ φ,?_,hx,
    points_of_readout _ hb hx,fun ψ hψ =>
      ⟨readout_mono _ hb hx hψ.tendsto_atTop,hbad ψ hψ⟩⟩
  unfold small at hr
  exact hr.comp hφ.tendsto_atTop

variable (W : Universal) (p : ℕ) [Fact p.Prime]
    (R : Lists W p) (C : OuterLists W p) (Z : Relations W p)

theorem actual_anchor : HasAnchor (checks W p R C Z) :=
  roster_anchor (Hon.Generate.concrete _ p (shapes W) (Hon.install Z R) C) (book W) scale
    (Hon.Generate.concrete_split (shapes W) (Hon.install Z R) C)

theorem ordinary_alternative (h2 : (2 : ZMod p) ≠ 0)
    (hz : RelativeT.Property (Internal.Presented (Hon.equations Z)) ⊤) :
    (∃ s : ℝ, 0 < s ∧ s < 1 ∧ ∀ i, ¬ halts i → Game.value (family W p R C Z i) ≤ s) ∨
      ¬ Algebras W p R C Z ∨ BadSequence (checks W p R C Z) layout p := by
  refine (alternative W p R C Z h2 hz).imp_right ?_
  intro hf
  by_cases hm : Algebras W p R C Z
  · letI : Fintype (checks W p R C Z).K := inferInstanceAs (Fintype (Hon.Slot (Ix W p)))
    exact Or.inr (sequential_failure _ (actual_anchor W p R C Z) hm hf)
  · exact Or.inl hm

theorem point_gap (h2 : (2 : ZMod p) ≠ 0)
    (hz : RelativeT.Property (Internal.Presented (Hon.equations Z)) ⊤)
    (ha : Algebras W p R C Z) (ht : PointCharts (checks W p R C Z) layout p) :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧
      (∀ i, ¬ halts i → Game.value (family W p R C Z i) ≤ s) ∧
      Compiles (family W p R C Z) s ∧
      ∀ i, (∃ z, Certificate W i z) ↔ s < Game.value (family W p R C Z i) :=
  thin_gap W p R C Z h2 hz ha (thin_of_point _ (actual_anchor W p R C Z) ht)

end LinearTest.Recovery
