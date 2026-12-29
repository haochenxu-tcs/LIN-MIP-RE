import IndexedGeometry
import InputPlan
import Advance.ControlDirect

/-!
## Direct profile extraction with a finite list of relations

A separate bound on the ground words appearing in the profile comparison
suffices. This avoids any need to bound costs along arbitrary patch links.
-/
noncomputable section
namespace PZK
open LinearTest LinearTest.Parity LinearTest.ChartsRecovery LinearTest.Table8 Filter
  LinearTest.BitGame LinearTest.BitGame.ExternalPorts LinearTest.Draw Finset
open scoped Topology Classical BigOperators
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

variable {H : ℕ → Type} {p : ℕ} [Fact p.Prime] {l : Filter ℕ}

namespace IndexedTape.Plan
section
variable {K F H : Type} {n : ℕ} {P : Plan K F n} {S : P.Points H p} (G : Geometry S)

def Geometry.profileErrorMean := weighted G.mass fun j =>
  𝔼 a, discrepancy (n*101) (G.patch j) (G.perm j) (chart (P.access a))

theorem Geometry.direct_costs :
    weighted G.family.mass (G.family.directCost (n*101) (fun o => guardWord (layout o))) =
      G.repairError + G.accessError + G.profileErrorMean + G.cutError := by
  simp only [Geometry.repairError,Geometry.accessError,Geometry.profileErrorMean,Geometry.cutError,
    weighted,Family.directCost,Family.mismatchMean,mul_add,sum_add_distrib]
  rfl

end

variable {K F : ℕ → Type} {n : ℕ}
    (P : ∀ i, Plan (K i) (F i) n) (S : ∀ i, (P i).Points (H i) p)
    (G : ∀ i, Geometry (S i))

structure FiniteDirectFits (δ C : ℝ) (l : Filter ℕ) : Prop where
  valid : ∀ i, (G i).Valid δ C
  repair : Tendsto (fun i => (G i).repairError) l (𝓝 0)
  access : Tendsto (fun i => (G i).accessError) l (𝓝 0)
  path : Tendsto (fun i => (G i).profileErrorMean) l (𝓝 0)
  cuts : Tendsto (fun i => (G i).cutError) l (𝓝 0)
  laws : ∀ w ∈ Hon.Generate.Center.groundTests layout,
    Tendsto (fun i => (G i).relationError w) l (𝓝 0)

theorem finite_tables {t : ℕ → ℕ} (e : ∀ i, Bits (t i) ≃ (P i).source.Ω)
    {δ C : ℝ} (hl : l ≤ atTop) (h2 : (2 : ZMod p) ≠ 0)
    (hd : 0 < δ) (hd' : δ ≤ 1) (hc : 0 ≤ C)
    (he : Tendsto (fun i => (S i).loss (e i)) l (𝓝 0))
    (h : FiniteDirectFits P S G δ C l) :
    ∃ (M : ℕ → ℕ) (_ : ∀ i, NeZero (M i)) (f : ∀ i, Tape.Tables layout (P i).target (M i)),
      Tendsto (fun i => joint layout (P i).target (M i) (f i)) l (𝓝 0) := by
  have hp : Tendsto (fun i => (G i).family.loss) l (𝓝 0) := by
    exact (funext (fun i => (G i).loss_eq (e i))).symm ▸ he
  have hg : Tendsto (fun i => weighted (G i).family.mass
      ((G i).family.directCost (n*101) (fun o => guardWord (layout o)))) l (𝓝 0) := by
    simp only [Geometry.direct_costs]
    simpa only [add_zero] using (((h.repair.add h.access).add h.path).add h.cuts)
  exact Hon.Generate.Center.common_tables layout (fun i => (G i).family) (n*101) hl h2 hd hd' hc
    (fun i => (G i).conditions (h.valid i)) hp hg h.laws

end IndexedTape.Plan

namespace Input.Index
open IndexedTape.Plan

theorem finite_halt (w : ℕ → Instance) (S : ∀ i, (plan (w i)).Points (H i) p)
    (G : ∀ i, Geometry (S i))
    {δ C : ℝ} (hl : l ≤ atTop) (h2 : (2 : ZMod p) ≠ 0)
    (hd : 0 < δ) (hd' : δ ≤ 1) (hc : 0 ≤ C)
    (he : Tendsto (fun i => (S i).loss (coins (w i))) l (𝓝 0))
    (h : FiniteDirectFits (K := fun _ => Key) (F := fun i => Group (w i)) (n := width)
      (fun i => plan (w i)) S G δ C l) :
    ∀ᶠ i in l, Halt (w i).E := by
  obtain ⟨M,hM,f,hf⟩ := finite_tables (K := fun _ => Key) (F := fun i => Group (w i))
    (n := width) (fun i => plan (w i)) S G (fun i => coins (w i)) hl h2 hd hd' hc he h
  filter_upwards [hf.eventually (gt_mem_nhds gap_pos)] with i hi
  exact recover (w i) (f i) hi.le

end Input.Index
end PZK
