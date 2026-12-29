import LinearTest.RepairSequence
import LinearTest.StarGeometry

/-!
# Conditional synthesis of the punctured chamber theorem, P Theorem 4.2

Two geometric constructions are still required of the original glued
actions. The first is a measured incidence model representing the
three moments along each nonprincipal ultrafilter. The second is an
identification of each stable survivor system with its connected
components, preserving the given coordinates and symmetries.

Neither construction takes a scalar test word as input. The construction
of the code, its invariance, distance, density and the limit conclusion
are derived here. The field threshold is the one in Flags.threshold.
-/
noncomputable section
namespace LinearTest.Repair
open Finset Star Flags Flags.Chart Selection Pruning Filter
open scoped BigOperators Classical Topology

variable {p : ℕ} [Fact p.Prime]

structure Cover (A : Source p) (M : ℕ) (δ η : ℝ) where
  I : Type
  [fin : Fintype I]
  C : I → Component p M δ η
  S : Selection A C

namespace Cover
attribute [instance] fin

variable {M m q : ℕ} {δ η : ℝ} {A : Source p} (D : Cover A M δ η)

def Compatible (L : Type) [Group L] [MulAction L A.F] : Prop :=
  ∀ a : L, ∃ H : Symmetry D.C, ∀ i j, a • D.S.flag ⟨i,j⟩ =
    D.S.flag ⟨H.σ i,H.φ i j⟩

abbrev chosen (q : ℕ) := big D.C A (q:ℝ)
abbrev Word (q : ℕ) := ∀ i, (D.chosen q i).T → ZMod p
def code (q : ℕ) := Component.unionCode (D.chosen q)
def density (q : ℕ) := ∑ i, fraction A (D.chosen q) i
def weight (q : ℕ) (f : D.Word q) := mass (fraction A (D.chosen q)) f

/-- Mismatch count divided by the number of original flags. -/
def discrepancy (q : ℕ) (X : A.Input) (g : D.Word q) :=
  (∑ j : Σ i, (D.chosen q i).F, ind (A.value X ((D.S.keep q).flag j) ≠
    g j.1 ((D.chosen q j.1).G.tri j.2))) / Fintype.card A.F

theorem discrepancy_eq (X : A.Input) (g : D.Word q) :
    D.discrepancy q X g = Component.loss (D.chosen q) (fraction A (D.chosen q))
      ((D.S.keep q).restrict X) g := by
  unfold discrepancy Component.loss Component.diff
  rw [Selection.sampling]
  congr 1
  apply sum_congr rfl
  rintro ⟨i,j⟩ _
  exact congrArg (fun x => ind (x ≠ g i ((D.chosen q i).G.tri j))) ((D.S.keep q).read X i j).symm

theorem distance (hp : Sufficient m p δ η) (hq : 0 < q) (f : D.Word q) (hf : f ∈ D.code q)
    (hn : f ≠ 0) : lower (1/Real.sqrt p) η / (2*(q:ℝ)) ≤ D.weight q f :=
  Component.weighted_distance _ _ hp (by exact_mod_cast hq : 0 < (q:ℝ))
    (fun i => i.property) f hf hn

theorem invariant (L : Type) [Group L] [MulAction L A.F]
    (hc : D.Compatible L) (q : ℕ) (a : L) :
    (∀ j ∈ Set.range (D.S.keep q).flag, a • j ∈ Set.range (D.S.keep q).flag) ∧
    ∃ H : Symmetry D.C, (∀ i j, a • D.S.flag ⟨i,j⟩ = D.S.flag ⟨H.σ i,H.φ i j⟩) ∧
      ∀ g ∈ D.code q, H.action A q g ∈ D.code q := by
  obtain ⟨H,hh⟩ := hc a
  exact ⟨H.range_invariant A q D.S (fun j => a • j) hh,H,hh,fun _ hg => H.invariant A q hg⟩

end Cover

variable {M m q : ℕ} {δ η : ℝ}

/-- A geometric decomposition hypothesis only. It references all the
survivors before applying any mass cutoff. -/
def Decomposes (A : Source p) (L : Type) [Group L] [MulAction L A.F]
    [MulAction L A.V] [MulAction L A.E] (M : ℕ) (δ η : ℝ) : Prop :=
  ∀ (B : Set A.V) (R : Set A.E), Corners.Inv L B → Corners.Inv L R → A.H.Symm R →
    Corners.Inv L {i | ¬ A.H.lost B R i} → A.H.Stable δ η B R →
      ∃ D : Cover A M δ η, D.S.Complete B R ∧ D.Compatible L

omit [Fact p.Prime] in
theorem positive_distance (hp : Sufficient m p δ η) (hq : 0 < q) :
    0 < lower (1/Real.sqrt p) η / (2*(q:ℝ)) := by
  have hb : beta (1/Real.sqrt p) η < 1/16 := hp.2.2.2.1.2.2.1
  have he : beta (1/Real.sqrt p) η / (1-beta (1/Real.sqrt p) η) < 1/2 := by
    apply (div_lt_iff₀ (by linarith only [hb] : 0 < 1 - beta (1/Real.sqrt p) η)).mpr
    linarith only [hb]
  exact div_pos (mul_pos (by norm_num) (sub_pos.mpr he)) (by positivity)

variable (A : ℕ → Source p) (L : ℕ → Type) [∀ n, Fintype (A n).E] [∀ n, Group (L n)] [∀ n, Fintype (L n)]
  [∀ n, MulAction (L n) (A n).F] [∀ n, MulAction (L n) (A n).V]
  [∀ n, MulAction (L n) (A n).E]

theorem punctured (hp : Sufficient m p δ η) (hq : 0 < q)
    (hmask : Tendsto (fun n => (A n).H.error) atTop (𝓝 0))
    (hm : ∀ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop →
      Nonempty (Corners.MomentModel (fun n => (A n).H) U q (1 / Real.sqrt p)))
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
  obtain ⟨B,R,hst,_,hl⟩ := Corners.geometric_pruning (A:=L) (fun n => (A n).H) hq hp hmask hm hc ha
  choose D hD he using fun n => hd n (B n) (R n) (hst n).1 (hst n).2.1 (hst n).2.2.1
    (hst n).2.2.2.1 (hst n).2.2.2.2
  refine ⟨D,Selection.full_density A (fun n => (D n).C) (fun n => (D n).S) hp hq hm B R hl hD,
    fun n => (D n).invariant (L n) (he n) q,positive_distance hp hq,
    fun n => (D n).distance hp hq,?_⟩
  intro X hg ht
  obtain ⟨g,hg',he'⟩ := Selection.original_correction A (fun n => (D n).C)
    (fun n => (D n).S) hp hq X hg ht
  exact ⟨g,hg',he'.congr' (Eventually.of_forall fun n => ((D n).discrepancy_eq (X n) (g n)).symm)⟩

end LinearTest.Repair
