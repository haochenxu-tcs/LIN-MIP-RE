import Advance.TransGuardMean

/-! # Weighted bound for the label part of the guard test
The actual address and the word of each occurrence are kept together.
The union over the finite family of shapes is used only for trace losses. -/
noncomputable section
set_option maxHeartbeats 360000
namespace LinearTest.Framing
open Finset Filter Equiv ChartsRecovery BitGame BitGame.ExternalPorts Draw Draw.Plan ExpanderMass
open scoped BigOperators Classical Topology

variable {r k p : ℕ} {O : Type} [Fact p.Prime] {P : Plan r k O} {S : P.Points p}
    (G : Geometry S) (A : Connection G) (V : O → Shape r)
    (site : ∀ j, P.J × Residue P.m → G.X j → ℝ)
    (amb : ∀ j, P.J × Residue P.m → Test.W (Ground r) → G.X j → ℝ)
    (tr : ∀ j, Test.W (Ground r) → G.X j → Prop)

def siteMean := weighted G.mass fun j =>
  𝔼 z : P.target.Ω, 𝔼 x : G.X j, ∑ i : Fin k, site j (P.target.name z i) x

def ambMean := weighted G.mass fun j =>
  𝔼 z : P.target.Ω, ∑ i : Fin k, ∑ g : Ground r, 𝔼 x : G.X j,
    amb j (P.target.name z i) (guardWord (V (P.ty (P.target.name z i))) g) x

def traceCost (w : Test.W (Ground r)) :=
  weighted G.mass fun j => density {x | ¬tr j w x}

variable [Fintype O] {δ C t : ℝ}

theorem labelCuts_bound (h : G.Valid δ C)
    (hp : ∀ j b g x, let w := guardWord (V (P.ty b)) g
      guardMiss (G.perm j) (A j) (G.lab j) b w x ≤
        2*(t + 2*site j b (read (G.perm j) w x) + site j b x + amb j b w x) +
          (if ¬tr j w x then (1:ℝ) else 0)) :
    labelCuts G A V ≤ (k:ℝ)*Fintype.card (Ground r)*(2*t) +
      6*Fintype.card (Ground r)*siteMean G site +
      2*ambMean G V amb +
      (k:ℝ)*(∑ o : O, ∑ g : Ground r, traceCost G tr (guardWord (V o) g)) := by
  haveI : Nonempty P.target.Ω := inferInstanceAs (Nonempty (Draw.Parameters P.m P.t))
  let m := fun j (o : O) (g : Ground r) => density {x | ¬tr j (guardWord (V o) g) x}
  let W := fun (z : P.target.Ω) (i : Fin k) g => guardWord (V (P.ty (P.target.name z i))) g
  unfold labelCuts siteMean ambMean traceCost
  refine guard_ranks_mean G.mass _ _ _ m _ _ _ h.nn h.prob ?_
  intro j
  let q := fun (z : P.target.Ω) (i : Fin k) => site j (P.target.name z i)
  let a := fun z i g => amb j (P.target.name z i) (W z i g)
  let c := fun z i g => guardMiss (G.perm j) (A j) (G.lab j) (P.target.name z i) (W z i g)
  refine guard_slots_mean (t:=t) q a c (m j) ?_
  intro z i g
  refine (guard_point_mean (read (G.perm j) (W z i g)) (q z i) (a z i g) (c z i g)
    (tr j (W z i g)) (hp j (P.target.name z i) g)).trans ?_
  refine add_le_add le_rfl ?_
  exact single_le_sum (f:=fun o => m j o g) (fun _ _ => density_nonneg _)
    (mem_univ (P.ty (P.target.name z i)))

end LinearTest.Framing
