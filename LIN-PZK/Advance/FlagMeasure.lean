import Advance.FlagAction
import Recovery.MassLift

/-! Quantitative two-sided sampling bounds. The first projection over auxiliary
colors is uniform before restricting to the selected flags. -/
noncomputable section
namespace LinearTest.Repair.Cover
open Finset BitGame Character Equiv
open scoped BigOperators Classical Topology
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 410000

variable {p M : ℕ} [Fact p.Prime] {δ η : ℝ} {A : Source p} (D : Cover A M δ η) (q : ℕ)

theorem event_bound (f : A.F → ℝ) (hn : ∀ x, 0 ≤ f x) :
    D.density q * (𝔼 x, f (D.event q x)) ≤ 𝔼 z, f z := by
  have hsum : ∑ x, f (D.event q x) ≤ ∑ z, f z := by
    let e : Fin (D.count q) ↪ A.F := ⟨D.event q,D.event_inj q⟩
    rw [show ∑ x, f (D.event q x) = ∑ z ∈ univ.map e, f z from (sum_map univ e f).symm]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hn i)
  rw [density_positions,div_mul_eq_mul_div]
  have he : (Fintype.card (D.Positions q) : ℝ) = Fintype.card (Fin (D.count q)) :=
    congrArg Nat.cast (Fintype.card_congr (D.enum q)).symm
  rw [he,Fintype.card_mul_expect,Fintype.expect_eq_sum_div_card]
  exact div_le_div_of_nonneg_right hsum (by positivity)

theorem event_lower (f : A.F → ℝ) (hu : ∀ x, f x ≤ 1) (hp : 0 < D.density q) :
    (𝔼 z, f z) - (1-D.density q) ≤ D.density q * (𝔼 x, f (D.event q x)) := by
  haveI : NeZero (D.count q) := ⟨(D.count_pos q hp).ne'⟩
  have h := D.event_bound q (fun z => 1 - f z) (fun z => sub_nonneg.mpr (hu z))
  simp only [expect_sub_distrib,expect_const univ_nonempty] at h
  linarith

end LinearTest.Repair.Cover
namespace LinearTest.PanelRepair.Atlas
open Finset Repair
open scoped Classical Topology BigOperators
variable {p M : ℕ} [Fact p.Prime] {δ η : ℝ} {L Y Q : Type} [Group L]
  [Fintype Y] [Nonempty Y] [Fintype Q] [Nonempty Q] [MulAction L (Y × Q)]
  {P : Atlas p L (Y × Q)}

theorem base_avg (P : Atlas p L (Y × Q)) (f : Y → ℝ) :
    (𝔼 z : P.source.F, f z.1.1) = 𝔼 y, f y := by
  change (𝔼 z : (Y × Q) × Tag, f z.1.1) = _
  rw [← univ_product_univ,expect_product,← univ_product_univ,expect_product]
  simp only [expect_const univ_nonempty]

variable (D : Cover P.source M δ η) (q : ℕ)
def project (i : Fin (D.count q)) : Y := (D.event q i).1.1

theorem sample_upper (f : Y → ℝ) (hn : ∀ y, 0 ≤ f y) :
    D.density q * (𝔼 i, f (project D q i)) ≤ 𝔼 y, f y :=
  (D.event_bound q (fun z => f z.1.1) (fun _ => hn _)).trans_eq (base_avg P f)

theorem sample_lower (f : Y → ℝ) (hu : ∀ y, f y ≤ 1) (hp : 0 < D.density q) :
    (𝔼 y, f y) - (1-D.density q) ≤ D.density q * (𝔼 i, f (project D q i)) := by
  rw [← base_avg P f]
  exact D.event_lower q _ (fun _ => hu _) hp

end LinearTest.PanelRepair.Atlas
