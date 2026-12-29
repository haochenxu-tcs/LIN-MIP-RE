import Recovery.MassH1
import LinearTest.StarGeometry

/-!
# Uniform H1 and invariant pruning without a measured model
-/
noncomputable section
namespace LinearTest.Pruning.Corners
open Finset Repair Filter Star
open scoped BigOperators Classical Topology

variable {F V E A : ℕ → Type} [∀ n, Fintype (F n)] [∀ n, Fintype (V n)]
    (G : ∀ n, Corners (F n) (V n) (E n)) {q p m : ℕ} [Fact p.Prime]

variable [∀ n, Fintype (E n)] [∀ n, Group (A n)] [∀ n, Fintype (A n)]
    [∀ n, MulAction (A n) (F n)] [∀ n, MulAction (A n) (V n)] [∀ n, MulAction (A n) (E n)]
    {v e : ℝ}

theorem geometric_finite (hq : 0 < q)
    (hs : Flags.Sufficient m p v e)
    (hmask : Tendsto (fun n => (G n).error) atTop (𝓝 0))
    (hm : CutFloor G q)
    (hc : ∀ n x, (G n).Geometry x m p)
    (ha : ∀ n, (G n).Action (A n)) :
    StableRestriction G A v e := by
  have hf := hs.2.2.2.1
  have hp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : Nat.Prime p).pos
  have hg : 0 < 1 / Real.sqrt p := by positivity
  have hw : 1/(p:ℝ) ≤ (1/Real.sqrt p)^2 := by
    rw [div_pow,one_pow,Real.sq_sqrt hp.le]
  obtain ⟨ε,hε,ht,hu⟩ := uniform_h1_finite G hg hf.1 hw hmask hm (fun n x => (hc n x).original)
  exact invariant_pruning G (by exact_mod_cast hq) (div_nonneg hg.le (by linarith only [hf.1])) hg.le
    hp hf.2.1 hε ht hmask hu (fun n => cross_of_original (G n) hg hw (fun x => (hc n x).original))
    ha (fun n x => (hc n x).degree) (fun n i => (hc n _).cap _)

end LinearTest.Pruning.Corners
