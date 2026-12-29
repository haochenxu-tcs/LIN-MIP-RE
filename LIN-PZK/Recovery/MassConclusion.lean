import Recovery.MassUniform
import LinearTest.RepairConclusion

/-!
# Punctured chamber codes from the finite cut criterion

The invariant mass hypothesis on the original flags now suffices for
the entire analytic part of the pruning and component selection proof.
Only the geometric assembly of survivors is passed in separately.
-/
noncomputable section
namespace LinearTest.Repair.Selection
open Finset Star Flags Flags.Chart Pruning Filter
open scoped BigOperators Classical Topology

variable {m p M q : ℕ} [Fact p.Prime] {δ η : ℝ} {I : ℕ → Type} [∀ n, Fintype (I n)]
    (A : ℕ → Source p) (C : ∀ n, I n → Component p M δ η) (S : ∀ n, Selection (A n) (C n))

theorem finite_full_density (hp : Sufficient m p δ η) (hq : 0 < q)
    (hmask : Tendsto (fun n => (A n).H.error) atTop (𝓝 0))
    (hm : Corners.CutFloor (fun n => (A n).H) q)
    (hc : ∀ n x, (A n).H.Geometry x m p)
    (B : ∀ n, Set (A n).V) (R : ∀ n, Set (A n).E)
    (hloss : Tendsto (fun n => (A n).H.loss (B n) (R n)) atTop (𝓝 0))
    (hd : ∀ n, (S n).Complete (B n) (R n)) :
    Tendsto (fun n => ∑ i, fraction (A n) (big (C n) (A n) q) i) atTop (𝓝 1) := by
  obtain ⟨he,_,ht,hf,_,hg,_⟩ := hp
  have hl : (1/Real.sqrt p)/(1-1/Real.sqrt p) ≤ 1/8 := by
    have hv := hf.2.1.vertex_loss
    unfold tol at ht
    linarith only [ht,hv,he]
  have hp' : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : Nat.Prime p).pos
  have hs : 1/(p:ℝ) ≤ (1/Real.sqrt p)^2 := by
    rw [div_pow,one_pow,Real.sq_sqrt hp'.le]
  obtain ⟨ε,_,hε,hw⟩ := Corners.uniform_h1_finite (fun n => (A n).H) hg hf.1 hs hmask hm
    (fun n x => (hc n x).original)
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  have hu := (hε.add hloss).const_mul (8:ℝ)
  simp only [add_zero,mul_zero] at hu
  have hsmall := (hu.add hloss).const_mul (q:ℝ)
  simp only [add_zero,mul_zero] at hsmall
  have ho : Tendsto (fun n => ((S n).keep q).omitted) atTop (𝓝 0) := by
    have hub := hloss.add hu
    rw [add_zero] at hub
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub
    · exact Eventually.of_forall fun _ => expect_nonneg fun _ _ => (ind_mem _).1
    filter_upwards [hsmall.eventually (gt_mem_nhds (show (0:ℝ) < 1/4 by norm_num))] with n hn
    exact (hd n).omitted_le hq' hl (hw n) (le_of_lt hn)
  have hl' := ho.const_sub (1:ℝ)
  rw [sub_zero] at hl'
  exact hl'.congr' (Eventually.of_forall fun n => ((S n).keep q).selected_mass.symm)

end LinearTest.Repair.Selection

namespace LinearTest.Repair
open Finset Star Flags Flags.Chart Selection Pruning Filter
open scoped BigOperators Classical Topology

variable {p : ℕ} [Fact p.Prime]

variable {M m q : ℕ} {δ η : ℝ}
variable (A : ℕ → Source p) (L : ℕ → Type) [∀ n, Fintype (A n).E] [∀ n, Group (L n)] [∀ n, Fintype (L n)]
  [∀ n, MulAction (L n) (A n).F] [∀ n, MulAction (L n) (A n).V]
  [∀ n, MulAction (L n) (A n).E]

theorem finite_punctured (hp : Sufficient m p δ η) (hq : 0 < q)
    (hmask : Tendsto (fun n => (A n).H.error) atTop (𝓝 0))
    (hm : Corners.CutFloor (fun n => (A n).H) q)
    (hc : ∀ n x, (A n).H.Geometry x m p)
    (ha : ∀ n, (A n).H.Action (L n))
    (hd : ∀ n, Decomposes (A n) (L n) M δ η) :
    ∃ D : ∀ n, Cover (A n) M δ η,
      Tendsto (fun n => (D n).density q) atTop (𝓝 1) ∧
      (∀ n (a : L n),
        (∀ j ∈ Set.range ((D n).S.keep q).flag, a • j ∈ Set.range ((D n).S.keep q).flag) ∧
        ∃ H : Symmetry (D n).C, (∀ i j, a • (D n).S.flag ⟨i,j⟩ =
          (D n).S.flag ⟨H.σ i,H.φ i j⟩) ∧
          ∀ g ∈ (D n).code q, H.action (A n) q g ∈ (D n).code q) ∧
      0 < lower (1/Real.sqrt p) η / (2*(q:ℝ)) ∧
      (∀ n f, f ∈ (D n).code q → f ≠ 0 →
        lower (1/Real.sqrt p) η / (2*(q:ℝ)) ≤ (D n).weight q f) ∧
      ∀ X : ∀ n, (A n).Input,
        Tendsto (fun n => (A n).glueRate (X n)) atTop (𝓝 0) →
        Tendsto (fun n => (A n).panelRate (X n)) atTop (𝓝 0) →
        ∃ g : ∀ n, (D n).Word q, (∀ n, g n ∈ (D n).code q) ∧
          Tendsto (fun n => (D n).discrepancy q (X n) (g n)) atTop (𝓝 0) := by
  obtain ⟨B,R,hst,_,hl⟩ := Corners.geometric_finite (A:=L) (fun n => (A n).H) hq hp hmask hm hc ha
  choose D hD he using fun n => hd n (B n) (R n) (hst n).1 (hst n).2.1 (hst n).2.2.1
    (hst n).2.2.2.1 (hst n).2.2.2.2
  refine ⟨D,Selection.finite_full_density A (fun n => (D n).C) (fun n => (D n).S) hp hq hmask hm hc B R hl hD,
    fun n => (D n).invariant (L n) (he n) q,positive_distance hp hq,
    fun n => (D n).distance hp hq,?_⟩
  intro X hg ht
  obtain ⟨g,hg',he'⟩ := Selection.original_correction A (fun n => (D n).C)
    (fun n => (D n).S) hp hq X hg ht
  exact ⟨g,hg',he'.congr' (Eventually.of_forall fun n => ((D n).discrepancy_eq (X n) (g n)).symm)⟩

end LinearTest.Repair

