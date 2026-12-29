import InputPlan
import Recovery.TSL3

/-!
# Common-period extraction for the indexed arithmetic predicates

The integral block group, chart stabilizers and translations are those
of the reference recovery proof. The actual fixed templates are allowed
to use a different address alphabet at every input. The proof needs the
pointwise word relations and the measured rejection and invariance errors
under the original joint query law.
-/

noncomputable section
namespace PZK.IndexedTape.Plan
open LinearTest LinearTest.Draw LinearTest.ChartsRecovery LinearTest.Table8
open Equiv Filter
open scoped Topology

variable {K F X : ℕ → Type} {n : ℕ} {l : Filter ℕ}
  [∀ i,Fintype (X i)] [∀ i,Nonempty (X i)]

theorem extract (P : ∀ i, Plan (K i) (F i) n)
    (Y : ∀ i, Ground 8 → Perm (X i)) (π : ∀ i, (P i).target.J → X i → Bool)
    (hl : l ≤ atTop) (hrel : Laws (ground 8) Y l)
    (h : Tendsto (fun i => nativeLoss (P i).target (fun o => guardWord (layout o))
      translate (ChartsRecovery.read (Y i)) (π i)) l (𝓝 0)) :
    ∃ (M : ℕ → ℕ) (_ : ∀ i, NeZero (M i)) (f : ∀ i, Tape.Tables layout (P i).target (M i)),
      Tendsto (fun i => joint layout (P i).target (M i) (f i)) l (𝓝 0) :=
  block_recovery Y layout (fun o => guardWord (layout o)) translate (ground 8)
    (fun o => fixedGenerators (layout o)) (by decide) Kazhdan.sl3_property
    (Levi.chartThree 8) (fun o => Levi.stabilizerThree _ _ (layout o).split)
    (fun o => eval_guard (layout o)) eval_translate hrel hl (fun i => (P i).target)
    (fun i => (P i).target_limited) π h

end PZK.IndexedTape.Plan

namespace PZK.Input.Index
open LinearTest LinearTest.Draw LinearTest.ChartsRecovery LinearTest.Table8
open Equiv Filter
open scoped Topology

variable {X : ℕ → Type} {l : Filter ℕ}
  [∀ i,Fintype (X i)] [∀ i,Nonempty (X i)]

/-- Arithmetic decoding after the passage from permutations and colors
to the actual cyclic tables. The inputs may vary along the whole filter. -/
theorem extract_halt (w : ℕ → Instance) (Y : ∀ i, Ground 8 → Perm (X i))
    (π : ∀ i, (plan (w i)).target.J → X i → Bool)
    (hl : l ≤ atTop) (hrel : Laws (ground 8) Y l)
    (h : Tendsto (fun i => nativeLoss (plan (w i)).target (fun o => guardWord (layout o))
      translate (ChartsRecovery.read (Y i)) (π i)) l (𝓝 0)) :
    ∀ᶠ i in l, Halt (w i).E := by
  obtain ⟨M,hM,f,hf⟩ := IndexedTape.Plan.extract (K := fun _ => Key) (F := fun i => Group (w i))
    (n := width) (fun i => plan (w i)) Y π hl hrel h
  filter_upwards [hf.eventually (gt_mem_nhds gap_pos)] with i hi
  exact recover (w i) (f i) hi.le

end PZK.Input.Index
