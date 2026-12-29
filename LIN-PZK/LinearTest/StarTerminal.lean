import LinearTest.StarSmall

/-! # Invariant stable restriction of asymptotically full density -/
noncomputable section
namespace LinearTest.Pruning.Corners
open Finset Repair Filter
open scoped BigOperators Classical Topology

variable {F V E A : ℕ → Type} [∀ n, Fintype (F n)] [∀ n, Fintype (V n)]
    [∀ n, Fintype (E n)] [∀ n, Group (A n)] [∀ n, Fintype (A n)]
    [∀ n, MulAction (A n) (F n)] [∀ n, MulAction (A n) (V n)] [∀ n, MulAction (A n) (E n)]
    (G : ∀ n, Corners (F n) (V n) (E n)) {q l γ p v e : ℝ}

/-- The deleted vertex and edge sets, and hence the surviving corners, are
invariant. The construction is independent of all scalar test words. -/
def StableRestriction (A : ℕ → Type) [∀ n, Group (A n)] [∀ n, MulAction (A n) (F n)]
    [∀ n, MulAction (A n) (V n)] [∀ n, MulAction (A n) (E n)] (v e : ℝ) : Prop :=
  ∃ (B : ∀ n, Set (V n)) (R : ∀ n, Set (E n)),
    (∀ n, Inv (A n) (B n) ∧ Inv (A n) (R n) ∧ (G n).Symm (R n) ∧
      Inv (A n) {i | ¬ (G n).lost (B n) (R n) i} ∧ (G n).Stable v e (B n) (R n)) ∧
    Tendsto (fun n => (G n).Bmass (B n) + (G n).Rmass (R n)) atTop (𝓝 0) ∧
    Tendsto (fun n => (G n).loss (B n) (R n)) atTop (𝓝 0)

theorem invariant_pruning {ε : ℕ → ℝ} {D : ℕ}
    (hq : 0 < q) (hl : 0 ≤ l) (hg : 0 ≤ γ) (hp : 0 < p)
    (h₄ : Thresholds l γ p v e)
    (hε : ∀ n, 0 ≤ ε n) (hew : Tendsto ε atTop (𝓝 0))
    (hmask : Tendsto (fun n => (G n).error) atTop (𝓝 0))
    (hw : ∀ n, (G n).ApproxH1 q l (ε n)) (hc : ∀ n, (G n).Cross γ)
    (ha : ∀ n, (G n).Action (A n))
    (hd : ∀ n x, ((G n).star x).card ≤ D)
    (hcap : ∀ n i, (G n).rate {(G n).edge i} ((G n).base i) ≤ 1/p) :
    StableRestriction G A v e := by
  choose B R hpath hstable using fun n =>
    bounded_run (ha n) hp h₄.vertex_pos h₄.edge_pos (hd n) (hcap n)
  have hbi (n) := (hpath n).1
  have hri (n) := (hpath n).2.1
  choose X Y k hx hy hx' hy' hist step using fun n => (hpath n).2.2.2
  have hδ := hmask.const_mul (2*(D:ℝ))
  rw [mul_zero] at hδ
  have ht := prune_limit G X Y k hq hl hg hp h₄ hε hew hmask hw hc hist
    (fun n => ⟨hx n,hy n⟩) step hδ
  simp only [hx',hy'] at ht
  refine ⟨B,R,fun n => ⟨hbi n,hri n,?_,?_,hstable n⟩,ht⟩
  · exact ((G n).history hp h₄.vertex_pos.le (hpath n).2.2.1).1
  · exact fun a i => ((ha n).lost (hbi n) (hri n) a i).not

end LinearTest.Pruning.Corners
