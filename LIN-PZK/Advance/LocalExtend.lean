import Advance.LocalPadding
import Advance.FlagLift

/-! The actual pair table relations, comparison of the adjacent
representatives and scalar affine tests survive vanishing edits. -/
noncomputable section
namespace LinearTest.PanelRepair
open Finset BitGame Character Equiv Repair Filter ExpanderMass
open scoped BigOperators Classical Topology
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 90000
attribute [local instance] Atlas.sourceF

namespace Template
open Atlas Repair.Flags Pruning
attribute [local instance] Atlas.sourceV Atlas.sourceE Atlas.sourceEdges
variable {p m : ℕ} [Fact p.Prime] {δ η : ℝ}
    {Q : Type} [Fintype Q] [Nonempty Q] (D : Template p Q)
    {L Y : ℕ → Type} [∀ n, CommGroup (L n)] [∀ n, Fintype (L n)]
    [∀ n, Fintype (Y n)] [∀ n, Nonempty (Y n)]
    (U : ∀ i n, D.J i → Equiv.Perm (Y n)) {I : Type} [Fintype I]
    (A : ∀ n, Free (L n) (Y n))

variable {X : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)]
    {e : ∀ n, X n ↪ Y n} (V : ∀ i n, D.J i → Perm (X n))
    (hu : ∀ i h, PanelEdits.Close e (fun n => U i n h) (fun n => V i n h))
    (he : FullRange e)

include hu
theorem close_raw (i : Fin 3) (a : D.J i) :
    PanelEdits.Close (FullRange.prod e Q) (D.raw U i a) (D.raw V i a) :=
  FullRange.pair_close (hu i a) ((D.quotient i).perm a)

include he
theorem move_common (hm : D.Common V) : D.Common U :=
  fun t h => (he.paired Q).lift (D.close_raw U V hu (exchange t).1 (D.right t h)) (D.close_raw U V hu t.1 (D.left t h)) (hm t h)

theorem move_product
    (ht : ∀ i h k, Tendsto (fun n => density
      {x | V i n h (V i n k x) ≠ V i n (h*k) x}) atTop (𝓝 0)) (i : Fin 3) (h k : D.J i) :
    Tendsto (fun n => density {x | U i n h (U i n k x) ≠ U i n (h*k) x}) atTop (𝓝 0) := by
  have hA := (hu i h).mul (hu i k)
  have hB : near (fun n => V i n h * V i n k) (fun n => V i n (h*k)) := by
    unfold near
    simp only [Equiv.Perm.mul_apply]
    exact ht i h k
  have hR := he.lift hA (hu i (h*k)) hB
  unfold near at hR
  simp only [Equiv.Perm.mul_apply] at hR
  exact hR

theorem move_color (f : ∀ n, Y n → ZMod p)
    (hf : D.GoodInput V (fun n => f n ∘ e n)) : D.GoodInput U f := by
  intro t
  apply he.small (s := D.input U f t)
  haveI : Fintype (D.D (D.kind t)) := by
    obtain ⟨i,b⟩ := t
    cases b
    · exact Fintype.ofEquiv _ (D.lineMap i).toEquiv.symm
    · exact Fintype.ofEquiv _ (D.rowMap i).toEquiv.symm
  let B := fun n (d : D.D (D.kind t)) =>
    {x | U t.1 n (D.translation t d) (e n x) ≠ e n (V t.1 n (D.translation t d) x)}
  let W := fun n => {x | ∃ d, x ∈ B n d}
  have hw := vanishing_union W B (fun _ _ h => h) (fun d => hu t.1 (D.translation t d))
  have hh := hw.add (hf t)
  rw [add_zero] at hh
  refine squeeze_zero (fun n => density_nonneg _) (fun n => ?_) hh
  apply density_union_bound
  intro x hx
  by_cases hw' : x ∈ W n
  · exact Or.inl hw'
  right
  intro hg
  apply hx
  obtain ⟨l,c,hl⟩ := hg
  refine ⟨l,c,fun d => ?_⟩
  have h' : U t.1 n (D.translation t d) (e n x) = e n (V t.1 n (D.translation t d) x) :=
    not_not.mp fun hne => hw' ⟨d,hne⟩
  exact (congrArg (f n) h').trans (hl d)

end Template
end LinearTest.PanelRepair
