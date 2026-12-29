import Advance.PacketPlan
import Advance.PacketColors
/-! # One deployed scheme tracking all color disagreements on fixed words
The resulting bounds on every retained cell are uniform for each
individual word, with no lower bound on a cell's ambient mass. -/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 200000
namespace LinearTest
open Filter Equiv Expand ExpanderMass Decomp Atom Finset Test
open Words (word)
open scoped Classical Topology BigOperators

namespace Path

private theorem reverse_color {X Y : Type} [Fintype X] (v : Perm X) (f : X → Y) :
    density {x | f (v⁻¹ x) ≠ f x} = density {x | f (v x) ≠ f x} := by
  rw [← pull_perm v {x | f (v⁻¹ x) ≠ f x}]
  apply congrArg density
  ext x
  simp only [Set.mem_preimage,Set.mem_setOf_eq,Perm.inv_apply_self]
  exact ne_comm

private theorem compose_color {X Y : Type} [Fintype X] (u v : Perm X) (f : X → Y) :
    density {x | f ((u*v) x) ≠ f x} ≤
    density {x | f (u x) ≠ f x} + density {x | f (v x) ≠ f x} := by
  rw [← pull_perm v {x | f (u x) ≠ f x}]
  refine density_union_bound ?_
  intro x hx
  exact or_iff_not_imp_left.mpr fun h e => hx ((not_not.mp h).trans e)

theorem color_stable {D Y : Type} {X : ℕ → Type} [∀ i, Fintype (X i)] {l : Filter ℕ}
    (F : ∀ i, X i → Y) (U : ∀ i, D → Perm (X i))
    (hc : ∀ d, Tendsto (fun i => density {x | F i (U i d x) ≠ F i x}) l (𝓝 0))
    (w : W D) :
    Tendsto (fun i => density {x | F i (execute U w i x) ≠ F i x}) l (𝓝 0) := by
  induction w with
  | nil =>
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun i => ?_)
    change (0:ℝ) = density {x | F i x ≠ F i x}
    simp [density,points]
  | cons z w ih =>
    have hz : Tendsto (fun i => density {x | F i (orient (U i) z x) ≠ F i x}) l (𝓝 0) := by
      rcases z with ⟨d,b⟩
      cases b
      · exact (hc d).congr' (Eventually.of_forall fun i => (reverse_color (U i d) (F i)).symm)
      · exact hc d
    have ht := hz.add ih
    rw [add_zero] at ht
    exact squeeze_zero (fun _ => density_nonneg _)
      (fun i => compose_color (orient (U i) z) (execute U w i) (F i)) ht

end Path

namespace Hon.FiniteImage
open Generate Draw BitGame Parity ChartsRecovery
open Pruning.Corners.ChamberSlots (avg_ind)
attribute [local irreducible] System.time System.span
variable {r k p : ℕ} [Fact p.Prime] {J O : Type} [Fintype J]
    (σ : J → Shape r) (P : Relators r J (H r p J)) (C : Lift.Laws (directionMap r p J))
    (B : Family r k O J)
    (S : ∀ i, ((concrete k p σ P C).pad B i).Points p) (η : ℝ)

theorem color_word (hcol : ColorStationary σ P C B S) (w : W (Controls r)) :
    Tendsto (fun i => density {x | field σ P C B S i
      (Path.execute (onControls σ P C B S) w i x) ≠ field σ P C B S i x}) atTop (𝓝 0) :=
  Path.color_stable (field σ P C B S) (onControls σ P C B S) hcol w

def colorCost (w : W (Controls r)) (i : ℕ) (x : Pt (S i).dim) :=
  Repair.ind (field σ P C B S i (Path.execute (onControls σ P C B S) w i x) ≠
    field σ P C B S i x)

theorem colorCost_mean (hcol : ColorStationary σ P C B S) (w : W (Controls r)) :
    Tendsto (fun i => 𝔼 x, colorCost σ P C B S w i x) atTop (𝓝 0) := by
  refine (color_word σ P C B S hcol w).congr' (Eventually.of_forall fun i => ?_)
  exact (avg_ind _).symm

section
variable {σ P C B S η}
def Scheme.TracksColors (M : Scheme σ P C B S η) :=
  ∀ w, M.T.Tracks (colorCost σ P C B S w)
end

theorem deploy_colors (hd : Deployed σ P C B S η) (hcol : ColorStationary σ P C B S) :
    ∃ M : Scheme σ P C B S η, M.TracksColors :=
  hd (colorCost σ P C B S) (fun _ _ _ => (Repair.ind_mem _).1)
    (colorCost_mean σ P C B S hcol)

theorem deploy_colors_with (hd : Deployed σ P C B S η) (hcol : ColorStationary σ P C B S)
    {E : Type} [Countable E] (F : E → ∀ i, Pt (S i).dim → ℝ)
    (hn : ∀ j i x, 0 ≤ F j i x) (hf : ∀ j, Tendsto (fun i => 𝔼 x, F j i x) atTop (𝓝 0)) :
    ∃ M : Scheme σ P C B S η, M.TracksColors ∧ ∀ j, M.T.Tracks (F j) := by
  let G := Sum.elim F (colorCost σ P C B S)
  have h₁ : ∀ j i x, 0 ≤ G j i x := by
    rintro (j|w) i x
    · exact hn j i x
    · exact (Repair.ind_mem _).1
  have h₂ : ∀ j, Tendsto (fun i => 𝔼 x, G j i x) atTop (𝓝 0) := by
    rintro (j|w)
    · exact hf j
    · exact colorCost_mean σ P C B S hcol w
  obtain ⟨M,hM⟩ := hd G h₁ h₂
  exact ⟨M,fun w => hM (.inr w),fun j => hM (.inl j)⟩

namespace Scheme
variable {σ P C B S η} (M : Scheme σ P C B S η)

theorem colors_uniform (ht : M.TracksColors) (w : W (Controls r)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ A : (M.T.S i).Cell, density {x : (M.T.S i).Space A |
      field σ P C B S i (Path.execute (onControls σ P C B S) w i x.val) ≠
      field σ P C B S i x.val} < ε := by
  filter_upwards [ht w ε hε] with i hi A
  rw [← avg_ind]
  exact hi A

theorem colors_along (ht : M.TracksColors) (w : W (Controls r))
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) (A : ∀ n, (M.T.S (φ n)).Cell) :
    Tendsto (fun n => density {x : (M.T.S (φ n)).Space (A n) |
      field σ P C B S (φ n) (Path.execute (onControls σ P C B S) w (φ n) x.val) ≠
      field σ P C B S (φ n) x.val}) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hφ.eventually (M.colors_uniform ht w hε)] with n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (density_nonneg _)]
  exact hn (A n)

end Scheme
end Hon.FiniteImage
end LinearTest
