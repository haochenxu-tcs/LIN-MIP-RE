import DummyTransfer
import DummyOrdinary

/-!
# Common subsequence for the arithmetic probes and the structural action

The representation, the field-valued signal, and the action all come
from a single selection. No convergence estimate is transferred between
two separately chosen subsequences.
-/
noncomputable section
namespace PZK.Input.Index.Dummy
open LinearTest LinearTest.Hon.Generate LinearTest.Internal LinearTest.Parity
  Filter Finset
open scoped Classical Topology BigOperators
local instance : Fintype template.Token := template.finite_token
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1250000
set_option Elab.async false
attribute [local irreducible] Hon.System.time Hon.System.span

variable {H : Type} [Fintype H] {p : ℕ} [Fact p.Prime] (A : Hon.System 8 0 J H)
  (w : ℕ → Instance)

def Joint (p : ℕ) [Fact p.Prime] : Prop :=
  ∃ (M : Draw.Plan.Presentation.MatrixData (A.pad (book w)) p)
    (S : ∀ i, (A.pad (book w) i).Points p) (d : ℕ → ℝ),
    (present A w).Readout M atTop S d ∧
    Tendsto (fun i => fixedLoss A (w i) (S i)) atTop (𝓝 0) ∧
    Tendsto (fun i => (pts (w i) A (S i)).loss (coins (w i))) atTop (𝓝 0)

theorem joint_limit (hp' : A.ExternalSplit) {B : Equations (Tag H)}
    (hi : Installed A w p B) (ht : Transport A w p)
    (R : ∀ i, Data H p (w i))
    (ha : Tendsto (fun i => ReflectSL.error (R i)
      (fun z => Test.compile p none (whole A p (w i) z))) atTop (𝓝 0))
    (hp : Tendsto (fun i => ReflectSL.periodError (R i) none) atTop (𝓝 0))
    (hD : ∀ D' : ∀ i, (R i).Mat,
      Tendsto (fun i => ReflectSL.phaseError (R i) none (D' i)) atTop (𝓝 0) →
      ∀ b : ℝ, b < 1/36 → ∀ᶠ i in atTop, b < (R i).mass (D' i)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Joint A (w ∘ φ) p := by
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have hl : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨S,d,h⟩ := read_points A w hi R ha hp hD U hl
  have hs := readout_of_reading A w ht h
  let e := fun i => fixedLoss A (w i) (S i)
  let f := fun i => (pts (w i) A (S i)).loss (coins (w i))
  have he : Tendsto e (U : Filter ℕ) (𝓝 0) := h.fixed
  have hf : Tendsto f (U : Filter ℕ) (𝓝 0) := h.probed
  have hb := he.abs.add hf.abs
  rw [abs_zero,zero_add] at hb
  obtain ⟨φ,hφ,hr,hb'⟩ := PZK.Dummy.ordinary_system A (book w) 0 hl hp' hs hb
  have split (u : ℕ → ℝ) (hu : ∀ i, |u i| ≤ |e i| + |f i|) :
      Tendsto (u ∘ φ) atTop (𝓝 0) := by
    have ht := hb'.neg
    rw [neg_zero] at ht
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le ht hb'
      (fun i => (abs_le.mp (hu (φ i))).1) (fun i => (abs_le.mp (hu (φ i))).2)
  exact ⟨φ,hφ,fun i => restricted A _ (R (φ i)),fun i => S (φ i),d ∘ φ,hr,
    split e (fun _ => le_add_of_nonneg_right (abs_nonneg _)),
    split f (fun _ => le_add_of_nonneg_left (abs_nonneg _))⟩

end PZK.Input.Index.Dummy
