import Advance.LocalWords
import Advance.LocalExtend

/-! Restricting table laws and words from a common enlargement. -/
noncomputable section
namespace LinearTest.PanelRepair
open Finset Equiv Filter ExpanderMass Pruning PanelEdits
open scoped BigOperators Classical Topology
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 200000

variable {X Y Z : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)]
    [∀ n, Fintype (Y n)] [∀ n, Nonempty (Y n)]
    [∀ n, Fintype (Z n)] [∀ n, Nonempty (Z n)]
    {e : ∀ n, X n ↪ Z n} {z : ∀ n, Y n ↪ Z n}
    {u v : ∀ n, Perm (X n)} {a b : ∀ n, Perm (Z n)}


namespace Template
open Atlas
variable {Q : Type} [Fintype Q] [Nonempty Q] {p : ℕ} [Fact p.Prime] (D : Template p Q)
  (V : ∀ i n, D.J i → Perm (Y n)) (W : ∀ i n, D.J i → Perm (Z n))
  (hz : FullRange z)
  (hw : ∀ i x, Close z (fun n => W i n x) (fun n => V i n x))

include hz hw
theorem down_common (hm : D.Common W) : D.Common V :=
  fun t x => close_reflect (hz.paired Q)
    (D.close_raw W V hw (exchange t).1 (D.right t x))
    (D.close_raw W V hw t.1 (D.left t x)) (hm t x)

theorem down_product
    (ht : ∀ i h k, Tendsto (fun n => density
      {x | W i n h (W i n k x) ≠ W i n (h*k) x}) atTop (𝓝 0)) (i : Fin 3) (h k : D.J i) :
    Tendsto (fun n => density {x | V i n h (V i n k x) ≠ V i n (h*k) x}) atTop (𝓝 0) := by
  have hB : near (fun n => W i n h * W i n k) (fun n => W i n (h*k)) := by
    unfold near
    simp only [Perm.mul_apply]
    exact ht i h k
  have hR := close_reflect hz ((hw i h).mul (hw i k)) (hw i (h*k)) hB
  unfold near at hR
  simp only [Perm.mul_apply] at hR
  exact hR

theorem down_color (f : ∀ n, Z n → ZMod p)
    (hf : D.GoodInput W f) : D.GoodInput V (fun n => f n ∘ z n) := by
  intro t
  haveI : Fintype (D.D (D.kind t)) := by
    obtain ⟨i,b⟩ := t
    cases b
    · exact Fintype.ofEquiv _ (D.lineMap i).toEquiv.symm
    · exact Fintype.ofEquiv _ (D.rowMap i).toEquiv.symm
  let B := fun n (d : D.D (D.kind t)) =>
    {x | W t.1 n (D.translation t d) (z n x) ≠ z n (V t.1 n (D.translation t d) x)}
  let E := fun n => {x | ∃ d, x ∈ B n d}
  have he := vanishing_union E B (fun _ _ h => h) (fun d => hw t.1 (D.translation t d))
  have hh := he.add (hz.restrict (s := D.input W f t) (hf t))
  rw [add_zero] at hh
  refine squeeze_zero (fun n => density_nonneg _) (fun n => ?_) hh
  apply density_union_bound
  intro x hx
  by_cases h : x ∈ E n
  · exact Or.inl h
  right
  intro hg
  apply hx
  obtain ⟨l,c,hl⟩ := hg
  refine ⟨l,c,fun d => ?_⟩
  have h' : W t.1 n (D.translation t d) (z n x) = z n (V t.1 n (D.translation t d) x) :=
    not_not.mp fun hne => h ⟨d,hne⟩
  exact (congrArg (f n) h'.symm).trans (hl d)

end Template
end LinearTest.PanelRepair
