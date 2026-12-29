import Recovery.FrFamily

/-! From the unframed and uncolored transport budgets to one common
period for all the arithmetic tests. -/
noncomputable section
namespace LinearTest.Framing
open Finset Filter Equiv BitGame BitGame.ExternalPorts ChartsRecovery Draw Draw.Plan
open scoped BigOperators Classical Topology
variable {r k p : ℕ} {O : Type} [Fact p.Prime]
    (P : ℕ → Plan r k O) (V : O → Shape r)
    (S : ∀ i, (P i).Points p) (G : ∀ i, Geometry (S i)) (A : ∀ i, Connection (G i))

structure Budgets (δ C : ℝ) (l : Filter ℕ) : Prop where
  valid : ∀ i, (G i).Valid δ C
  repair : Tendsto (fun i => (G i).repairError) l (𝓝 0)
  access : Tendsto (fun i => accessBudget (G i) (A i)) l (𝓝 0)
  path : Tendsto (fun i => pathBudget (G i) (A i)) l (𝓝 0)
  guards : Tendsto (fun i => Framing.guards (G i) (A i) V δ) l (𝓝 0)
  laws : ∀ w, Tendsto (fun i => lawBudget (G i) (A i) w) l (𝓝 0)

variable {δ C : ℝ} {l : Filter ℕ}

theorem assemble (hd : 0 < δ) (h : Budgets P V S G A δ C l) :
    Fits P V S (fun i => extend (G i) (A i)) δ C l := by
  have hv := fun i => extend_valid (G i) (A i) (h.valid i)
  refine ⟨hv,?_,?_,?_,?_,?_⟩
  · simpa only [same_repair] using h.repair
  · exact squeeze_zero (fun i => nn_access _ (hv i))
      (fun i => bound_access _ (A i) (h.valid i)) h.access
  · simpa only [exact_paths] using h.path
  · exact squeeze_zero (fun i => nn_guards _ (hv i) V)
      (fun i => bound_guards _ (A i) hd (h.valid i) V) h.guards
  · intro w
    simpa only [exact_laws] using h.laws w

theorem common [Fintype O] (ht : RelativeT.Property Gamma ⊤) (hl : l ≤ atTop)
    (h2 : (2 : ZMod p) ≠ 0) (hd : 0 < δ) (hd' : δ ≤ 1) (hc : 0 ≤ C)
    {F : Finset (Fin r → ℤ)} (hF : ∀ i, (P i).Fixed F)
    (v : ∀ i, (P i).Base) (u : ∀ i, Test.W (P i).Alphabet → Bool)
    (he : Tendsto (fun i => (S i).error (v i) (u i)) l (𝓝 0))
    (h : Budgets P V S G A δ C l) : Common P V l :=
  point_tables P V S _ ht hl h2 hd hd' hc hF v u he (assemble P V S G A hd h)

end LinearTest.Framing
