import Recovery.GeoEmbedded
import Recovery.MassConclusion

/-! # P 4.2 in flag coordinates with the finite invariant mass condition

The field threshold is chosen before the invariant mass parameter. We
use no hypothesis about moments or the geometry of *surviving* flags.
The same selected triangle system works for all input words. -/
noncomputable section
namespace LinearTest.Repair
open Finset Star Flags Flags.Chart Selection Pruning Filter
open scoped BigOperators Classical Topology

section
variable {m p q : ℕ} [Fact p.Prime] {δ η : ℝ}
variable (A : ℕ → Source p) (L : ℕ → Type) [∀ n, Fintype (A n).E] [∀ n, Group (L n)]
    [∀ n, Fintype (L n)] [∀ n, MulAction (L n) (A n).F] [∀ n, MulAction (L n) (A n).V]
    [∀ n, MulAction (L n) (A n).E]

def ChamberConclusion (m q : ℕ) (δ η : ℝ) : Prop :=
  ∃ D : ∀ n, Cover (A n) (p^m * (p * p^m)) δ η,
    (∀ n, (D n).Realizes q) ∧
    (∀ n, (D n).Acts q (L n)) ∧
    Tendsto (fun n => (D n).density q) atTop (𝓝 1) ∧
    (∀ n (a : L n),
      (∀ j ∈ Set.range ((D n).S.keep q).flag, a • j ∈ Set.range ((D n).S.keep q).flag) ∧
      ∃ H : Symmetry (D n).C, (∀ i j, a • (D n).S.flag ⟨i,j⟩ =
        (D n).S.flag ⟨H.σ i,H.φ i j⟩) ∧
        ∀ g ∈ (D n).code q, H.action (A n) q g ∈ (D n).code q) ∧
    0 < lower (1/Real.sqrt p) η / (2*(q:ℝ)) ∧
    (∀ n f, f ∈ (D n).code q → f ≠ 0 →
      lower (1/Real.sqrt p) η / (2*(q:ℝ)) ≤ (D n).relativeWeight q f) ∧
    ∀ X : ∀ n, (A n).Input,
      Tendsto (fun n => (A n).glueRate (X n)) atTop (𝓝 0) →
      Tendsto (fun n => (A n).panelRate (X n)) atTop (𝓝 0) →
      ∃ g : ∀ n, (D n).Word q, (∀ n, g n ∈ (D n).code q) ∧
        Tendsto (fun n => (D n).relativeError q (X n) (g n)) atTop (𝓝 0)

theorem punctured_from_geometry (hp : Sufficient m p δ η) (hq : 0 < q)
    (G : ∀ n, (A n).Assembly m) (H : ∀ n, (A n).Transports (L n))
    (hmask : Tendsto (fun n => (A n).H.error) atTop (𝓝 0))
    (hm : Corners.CutFloor (fun n => (A n).H) q) :
    ChamberConclusion A L m q δ η := by
  have hc := fun n => (G n).labels.geometry
  obtain ⟨B,R,hst,_,hl⟩ := Corners.geometric_finite (A:=L) (fun n => (A n).H) hq hp hmask hm hc
    (fun n => (H n).action)
  let D := fun n => (G n).cover (H n) (B n) (hst n).2.2.1 (hst n).2.2.2.2
  have hD : ∀ n, (D n).S.Complete (B n) (R n) :=
    fun n => (G n).complete (H n) (B n) (hst n).2.2.1 (hst n).2.2.2.2
  have he : ∀ n, (D n).Compatible (L n) := fun n =>
    (G n).compatible (H n) (B n) (hst n).2.2.1 (hst n).2.2.2.2 (hst n).2.2.2.1
  have hd : Tendsto (fun n => (D n).density q) atTop (𝓝 1) :=
    Selection.finite_full_density A (fun n => (D n).C) (fun n => (D n).S) hp hq hmask hm hc B R hl hD
  have hr : ∀ n, (D n).Realizes q :=
    fun n => (G n).realizes (H n) (B n) (hst n).2.2.1 (hst n).2.2.2.2 q
  refine ⟨D,hr,fun n => (D n).acts q (hr n) (H n).action (he n),
    hd,fun n => (D n).invariant (L n) (he n) q,positive_distance hp hq,
    fun n => (D n).distance_retained q hp hq,?_⟩
  intro X hg ht
  obtain ⟨g,hg',he'⟩ := Selection.original_correction A (fun n => (D n).C)
    (fun n => (D n).S) hp hq X hg ht
  exact ⟨g,hg',Cover.error_limit q D hd X g (he'.congr'
    (Eventually.of_forall fun n => ((D n).discrepancy_eq (X n) (g n)).symm))⟩

end

/-- The threshold is independent of q and of the entire sequence. -/
theorem chamber_threshold (m : ℕ) :
    ∃ (δ η : ℝ) (N : ℕ), ∀ (p : ℕ), N ≤ p → ∀ [Fact p.Prime] (q : ℕ), 0 < q →
      ∀ (A : ℕ → Source p) (L : ℕ → Type) [∀ n, Fintype (A n).E] [∀ n, Group (L n)]
        [∀ n, Fintype (L n)] [∀ n, MulAction (L n) (A n).F] [∀ n, MulAction (L n) (A n).V]
        [∀ n, MulAction (L n) (A n).E],
      (∀ n, (A n).Assembly m) → (∀ n, (A n).Transports (L n)) →
      Tendsto (fun n => (A n).H.error) atTop (𝓝 0) →
      Corners.CutFloor (fun n => (A n).H) q → ChamberConclusion A L m q δ η := by
  obtain ⟨δ,η,N,hN⟩ := Flags.threshold m
  refine ⟨δ,η,N,?_⟩
  intro p hp _ q hq A L _ _ _ _ _ _
  exact punctured_from_geometry A L (hN p hp) hq

end LinearTest.Repair
