import LinearTest.RepairDistance
import LinearTest.RepairStarDistance

/-!
# Coordinates on a punctured mixed star

The mask records exactly the surviving chambers. The two sides are
the row and line partitions in the selected coordinates, respectively.
-/
noncomputable section
namespace LinearTest.Repair.Flags
open Finset Star
open scoped BigOperators Classical

variable {F V E T : Type} [Fintype F] (G : Flags F V E T)
variable (v : V) (p : ℕ) [Fact p.Prime] (U : Type) [AddCommGroup U]
  [Module (ZMod p) U] [Fintype U]

def rkey (x : W U p) := x.2
def lkey (x : W U p) := (x.1,x.2.2-x.2.1 • x.1)

structure Chart where
  θ : F → W U p
  m : W U p → ℝ
  mask : ∀ x, m x = 0 ∨ m x = 1
  flip : ∀ i ∈ G.star v, θ (G.flip i) = θ i
  unique : ∀ i ∈ G.star v, ∀ j ∈ G.star v, G.tri i = G.tri j → θ i = θ j
  rows : ∀ i ∈ G.star v, ∀ j ∈ G.star v, G.side i = 1 → G.side j = 1 →
    (G.edge i = G.edge j ↔ rkey p U (θ i) = rkey p U (θ j))
  lines : ∀ i ∈ G.star v, ∀ j ∈ G.star v, G.side i ≠ 1 → G.side j ≠ 1 →
    (G.edge i = G.edge j ↔ lkey p U (θ i) = lkey p U (θ j))
  mass : ∀ f g : W U p → ℝ,
    (𝔼 x, m x) * G.avg v (fun i => if G.side i = 1 then f (θ i) else g (θ i)) =
      (𝔼 x, m x * (f x + g x)) / 2

end LinearTest.Repair.Flags
