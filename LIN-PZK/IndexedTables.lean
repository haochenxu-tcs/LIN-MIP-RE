import IndexedGeometry
import ChartExtraction

/-!
## From the geometric estimates to arithmetic acceptance

All tests for an instance use the same rank, and the resulting tables
share one cyclic period. Applying the arithmetic decoder to the resulting
sequence proves eventual acceptance in the input language.
-/
noncomputable section
namespace PZK
open LinearTest LinearTest.Parity LinearTest.ChartsRecovery LinearTest.Table8 Filter
open scoped Topology
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 8192

variable {H : ℕ → Type} {p : ℕ} [Fact p.Prime] {l : Filter ℕ}

namespace IndexedTape.Plan

theorem point_tables {K F : ℕ → Type} {n : ℕ}
    (P : ∀ i, Plan (K i) (F i) n) (S : ∀ i, (P i).Points (H i) p)
    (G : ∀ i, Geometry (S i))
    {t : ℕ → ℕ} (e : ∀ i, Bits (t i) ≃ (P i).source.Ω)
    {δ C : ℝ} (hl : l ≤ atTop) (h2 : (2 : ZMod p) ≠ 0)
    (hd : 0 < δ) (hd' : δ ≤ 1) (hc : 0 ≤ C)
    (he : Tendsto (fun i => (S i).loss (e i)) l (𝓝 0))
    (h : Fits P S G δ C l) :
    ∃ (M : ℕ → ℕ) (_ : ∀ i, NeZero (M i)) (f : ∀ i, Tape.Tables layout (P i).target (M i)),
      Tendsto (fun i => joint layout (P i).target (M i) (f i)) l (𝓝 0) := by
  obtain ⟨j,_,hlaw,hcost⟩ := native_sequence P S G e hl h2 hd hd' hc he h
  exact extract (X := fun i => (G i).X (j i)) P (fun i => (G i).perm (j i))
    (fun i => (G i).bits (j i)) hl hlaw hcost

end IndexedTape.Plan

namespace Input.Index
open IndexedTape.Plan

theorem geometry_halt (w : ℕ → Instance) (S : ∀ i, (plan (w i)).Points (H i) p)
    (G : ∀ i, Geometry (S i))
    {δ C : ℝ} (hl : l ≤ atTop) (h2 : (2 : ZMod p) ≠ 0)
    (hd : 0 < δ) (hd' : δ ≤ 1) (hc : 0 ≤ C)
    (he : Tendsto (fun i => (S i).loss (coins (w i))) l (𝓝 0))
    (h : Fits (K := fun _ => Key) (F := fun i => Group (w i)) (n := width)
      (fun i => plan (w i)) S G δ C l) :
    ∀ᶠ i in l, Halt (w i).E := by
  obtain ⟨M,hM,f,hf⟩ := point_tables (K := fun _ => Key) (F := fun i => Group (w i))
    (n := width) (fun i => plan (w i)) S G (fun i => coins (w i)) hl h2 hd hd' hc he h
  filter_upwards [hf.eventually (gt_mem_nhds gap_pos)] with i hi
  exact recover (w i) (f i) hi.le

end Input.Index
end PZK
