import Advance.UniformComm
/-! An actual ordinary readout on any subsequence preserving a countable
family of losses. There is no claim that its range belongs to the filter. -/
noncomputable section
namespace LinearTest.Recovery
open Draw Draw.Plan Draw.Plan.Presentation Filter Finset Framing ChartsRecovery
open Test Words BitGame BitGame.ExternalPorts Parity Atom
open scoped Classical Topology Matrix BigOperators
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 410000
attribute [local irreducible] Hon.System.time Hon.System.span

variable {r k L p : ℕ} {O : Type} {P : ℕ → Plan r k O} (D : Presentation P L)

theorem floor_error {f : ℕ → ℝ} {l : Filter ℕ} {a : ℝ} :
    (∀ b, b < a → ∀ᶠ i in l, b < f i) ↔
      Tendsto (fun i => max 0 (a - f i)) l (𝓝 0) := by
  constructor
  · intro h
    refine tendsto_order.mpr ⟨fun b hb => Eventually.of_forall
      (fun i => hb.trans_le (le_max_left _ _)), fun b hb => ?_⟩
    filter_upwards [h (a-b) (by linarith)] with i hi
    exact max_lt hb (by linarith)
  · intro h b hb
    filter_upwards [h.eventually_lt_const (sub_pos.mpr hb)] with i hi
    have := (le_max_right 0 (a - f i)).trans_lt hi
    linarith

variable [Fact p.Prime] {l : Filter ℕ} {R : MatrixData P p}
  {S : ∀ i, (P i).Points p} {d : ℕ → ℝ}

theorem realize (ha : HasAnchor D) (h : D.Readout R l S d) :
    ∃ c : ℕ → ℕ → ℝ, (∀ j, Tendsto (c j) l (𝓝 0)) ∧
      ∀ φ : ℕ → ℕ, (∀ j, Tendsto (c j ∘ φ) atTop (𝓝 0)) →
        (D.along φ).Readout (fun i => R (φ i)) atTop (fun i => S (φ i)) (d ∘ φ) := by
  choose b hb hc using uniform_comm D ha h
  let c : ℕ → ℕ → ℝ
    | 0 => d
    | 1 => fun i => (N (S i).dim - size R i) / size R i
    | 2 => fun i => max 0 (1/36 - Atom.failure (liftColor (S i).dim (S i).f))
    | 3 => fun i => 𝔼 z, pointLoss (D.u i) (S i).read (S i).f (D.tests i z)
    | 4 => fun i => (S i).error (D.v i) (D.u i)
    | n+5 => b n
  refine ⟨c,?_,fun φ hp => ?_⟩
  · rintro (_|_|_|_|_|n)
    · exact h.decay
    · exact h.dimension
    · exact floor_error.mp h.signal
    · exact h.allLoss
    · exact h.loss
    · exact hb n
  · refine ⟨fun i => h.positive (φ i),hp 1,hp 0,fun i => h.product (φ i),
      fun i => h.offsets (φ i),floor_error.mpr (hp 2),hp 3,hp 4,?_⟩
    intro j hu he
    obtain ⟨n,hn⟩ := (eligible_iff (D.along φ) j).mpr ⟨hu,he⟩
    exact ⟨b n ∘ φ,hp (n+5),fun i => hc n (φ i) (j i) (hn i)⟩

theorem ordinary_readout [NeBot l] (hl : l ≤ atTop) (ha : HasAnchor D) (h : D.Readout R l S d) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (D.along φ).Readout (fun i => R (φ i)) atTop (fun i => S (φ i)) (d ∘ φ) := by
  obtain ⟨c,hc,ht⟩ := realize D ha h
  obtain ⟨φ,hφ,hf⟩ := diagonal hl c hc
  exact ⟨φ,hφ,ht φ hf⟩

/-- The ordinary-sequence criterion only quantifies over permutation/color data.
External commutation is uniform even for index-dependent choices of native letters. -/
structure PointData (p : ℕ) [Fact p.Prime] (S : ∀ i, (P i).Points p) (d : ℕ → ℝ) : Prop where
  positive : ∀ i, 0 < N (S i).dim
  decay : Tendsto d atTop (𝓝 0)
  product : ∀ i a b, disagreement ((S i).external a * (S i).external b)
    ((S i).external (a*b)) ≤ 45 * (d i)^2
  offsets : ∀ i a b, disagreement ((S i).external (offset a) * (S i).external (offset b))
    ((S i).external (offset (a+b))) ≤ 45 * (d i)^2
  signal : ∀ b : ℝ, b < 1/36 → ∀ᶠ i in atTop, b < Atom.failure (liftColor (S i).dim (S i).f)
  allLoss : Tendsto (fun i => 𝔼 z, pointLoss (D.u i) (S i).read (S i).f (D.tests i z))
    atTop (𝓝 0)
  loss : Tendsto (fun i => (S i).error (D.v i) (D.u i)) atTop (𝓝 0)
  comm : ∀ n, ∃ b : ℕ → ℝ, Tendsto b atTop (𝓝 0) ∧ ∀ i j, Eligible D n i j →
      ∀ s, commError (S i) (j,s) ≤ b i

theorem points_of_readout (ha : HasAnchor D) (h : D.Readout R atTop S d) :
    PointData D p S d :=
  ⟨h.positive,h.decay,h.product,h.offsets,h.signal,h.allLoss,h.loss,uniform_comm D ha h⟩

def PointCharts (V : O → Shape r) (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (e : ℕ → ℕ) (S : ∀ i, (P (e i)).Points p) (d : ℕ → ℝ),
    PointData (D.along e) p S d →
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ BudgetAt ((P ∘ e) ∘ ψ) V (fun n => S (ψ n)) atTop

theorem thin_of_point {V : O → Shape r} (ha : HasAnchor D) (h : PointCharts D V p) :
    ThinCharts D V p := by
  intro e M _ U _ S d hs
  obtain ⟨c,hc,ht⟩ := realize (D.along e) (anchor_along D ha e) hs
  refine ⟨c,hc,fun φ _ hp => ?_⟩
  exact h (e ∘ φ) (fun i => S (φ i)) (d ∘ φ)
    (points_of_readout _ (anchor_along D ha (e ∘ φ)) (ht φ hp))

end LinearTest.Recovery
