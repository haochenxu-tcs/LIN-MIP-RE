import LinearTest.StarLimit
import LinearTest.RepairOriginal
import LinearTest.StarParams

/-! # From mixed stars and realized limits to the surviving subcomplex

This combines measured H1, the finite mixed-link calculation, the actual
priority pruning process, and the two prefix estimates. The construction
of MomentModel for a given sequence of almost actions is separate.
-/
noncomputable section
namespace LinearTest.Pruning.Corners
open Finset Repair Filter Star
open scoped BigOperators Classical Topology

variable {F V E A : ℕ → Type} [∀ n, Fintype (F n)] [∀ n, Fintype (V n)]
    [∀ n, Fintype (E n)] [∀ n, Group (A n)] [∀ n, Fintype (A n)]
    [∀ n, MulAction (A n) (F n)] [∀ n, MulAction (A n) (V n)] [∀ n, MulAction (A n) (E n)]
    (G : ∀ n, Corners (F n) (V n) (E n)) {q p D : ℕ} {v e : ℝ}

theorem from_limits [Fact p.Prime] (hq : 0 < q)
    (hg : 1 / Real.sqrt p < 1/2)
    (h₄ : Thresholds ((1 / Real.sqrt p)/(1-1 / Real.sqrt p)) (1 / Real.sqrt p) p v e)
    (hmask : Tendsto (fun n => (G n).error) atTop (𝓝 0))
    (hm : ∀ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop →
      Nonempty (MomentModel G U q (1 / Real.sqrt p)))
    (hc : ∀ n x, ∃ (U : Type) (_ : AddCommGroup U) (_ : Module (ZMod p) U) (_ : Fintype U),
      Nonempty ((G n).Original x p U))
    (ha : ∀ n, (G n).Action (A n))
    (hd : ∀ n x, ((G n).star x).card ≤ D)
    (hcap : ∀ n i, (G n).rate {(G n).edge i} ((G n).base i) ≤ 1/(p:ℝ)) :
    StableRestriction G A v e := by
  have hp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : Nat.Prime p).pos
  have hg' : 0 < 1 / Real.sqrt p := by positivity
  have hs : 1/(p:ℝ) ≤ (1/Real.sqrt p)^2 := by
    rw [div_pow,one_pow,Real.sq_sqrt hp.le]
  obtain ⟨ε,hε,ht,hw⟩ := uniform_h1 G hq hg' hg hm
  exact invariant_pruning G (by exact_mod_cast hq) (div_nonneg hg'.le (by linarith)) hg'.le
    hp h₄ hε ht hmask hw (fun n => cross_of_original (G n) hg' hs (hc n)) ha hd hcap

end LinearTest.Pruning.Corners
