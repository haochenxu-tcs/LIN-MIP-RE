import Advance.LocalConcrete
/-! Positive color mass reaches a concrete component and survives
passage to the free core even when its overall mass vanishes. -/
noncomputable section
namespace LinearTest.Expand
open Filter ExpanderMass Finset Decomp Pruning.Corners.ChamberSlots
open scoped Classical Topology BigOperators

theorem nz_mean {p : ℕ} {X : Type} [Fintype X] (f : X → ZMod p) :
    (𝔼 x, LinearTest.Repair.ind (f x ≠ 0)) = density {x | f x ≠ 0} := avg_ind _

theorem signal_cell {G I X : Type} [Fintype I] [Fintype X] [Nonempty X] {a : I → G} {h : ℝ}
    (s : Stage a h X) {p : ℕ} (f : X → ZMod p)
    (hm : density (missing s.K) < 1/144)
    (hf : 1/48 < Atom.failure f) :
    ∃ u : s.Cell, 1/72 ≤ density {x : s.Space u | f x.val ≠ 0} := by
  by_contra! hbad
  let F := fun x => 1 - LinearTest.Repair.ind (f x ≠ 0)
  have hn (x) : 0 ≤ F x := sub_nonneg.mpr (LinearTest.Repair.ind_mem _).2
  have hl (u : Set X) (hu : u ∈ s.K) : 1 - 1/72 ≤ mean F u := by
    haveI : Nonempty u := (s.ne u hu).to_subtype
    rw [mean]
    simp only [F,expect_sub_distrib,expect_const univ_nonempty]
    have hb := hbad ⟨u,hu⟩
    exact sub_le_sub_left ((nz_mean (fun x : u => f x.val)).trans_le hb.le) _
  have hc := weight_bound s.K s.disj s.ne F hn hl
  rw [density_compl] at hc
  simp only [F,expect_sub_distrib,expect_const univ_nonempty] at hc
  have he : (𝔼 x, LinearTest.Repair.ind (f x ≠ 0)) = Atom.failure f := by
    rw [nz_mean,density,Atom.failure]
    congr 2
    apply congrArg Finset.card
    ext x
    simp
  linarith

namespace Ready
variable {J I : Type} [Fintype I] {X : ℕ → Type} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    {ε : ℕ → ℝ} {σ : ∀ i, I → Equiv.Perm (X i)}
    {M : ∀ i, Marks J I (X i) (σ i) (ε i)} {h : ℝ} {k : ℕ}
    (R : Ready M h k) {p : ℕ}

theorem signal_core (F : ∀ n, R.Z n → ZMod p) (v : ∀ i, X i → ZMod p)
    (he : ∀ n x, F n (R.e n x) = v (n+k) x)
    (hs : ∀ᶠ i in atTop, 1/72 ≤ density {x | v i x ≠ 0}) :
    ∀ᶠ n in atTop, 1/144 ≤
      (𝔼 y : ↥(R.Y n), LinearTest.Repair.ind (F n y.val ≠ 0)) := by
  haveI : ∀ n, Nonempty (R.Z n) := fun n => ⟨(R.ne n).choose⟩
  haveI : ∀ n, Nonempty ↥(R.Y n) := fun n => (R.ne n).to_subtype
  have h₁ := R.fullRange
  have h₂ := R.subRange
  unfold PanelRepair.FullRange at h₁ h₂
  filter_upwards [(tendsto_add_atTop_nat k).eventually hs,
    h₁.eventually_lt_const (by norm_num : (0:ℝ) < 1/288),
    h₂.eventually_lt_const (by norm_num : (0:ℝ) < 1/288)] with n hn h₁' h₂'
  let S := {x | F n x ≠ 0}
  have hpre : R.e n ⁻¹' S = {x | v (n+k) x ≠ 0} := by ext; simp [S,he]
  have hu := pull_upper (R.e n) S
  rw [hpre] at hu
  have hl := pull_lower (R.z n) S
  have hr : (𝔼 y : ↥(R.Y n), LinearTest.Repair.ind (F n y.val ≠ 0)) =
      density (R.z n ⁻¹' S) := avg_ind _
  rw [hr]
  exact le_trans (by linarith) hl

end Ready
end LinearTest.Expand
