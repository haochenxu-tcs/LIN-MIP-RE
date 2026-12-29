import LinearTest.Pruning
import Mathlib.Algebra.BigOperators.Expect

/-!
# Ordered incidence flags of a retained chamber complex

A flag is a triangle with a distinguished vertex and an ordering of
its two other vertices. Swapping the first two vertices reverses a
directed panel. Flipping the last two exchanges the two sides of a
bipartite link. Directed panels are indexed separately, so parallel
panels and nonconstant vertex degrees are allowed.
-/
noncomputable section
namespace LinearTest.Repair
open Finset
open scoped Classical BigOperators

variable {F V E T : Type}

structure Flags (F V E T : Type) where
  base : F → V
  edge : F → E
  tri : F → T
  swap : Equiv.Perm F
  flip : Equiv.Perm F
  side : F → ℝ
  swap_sq : Function.Involutive swap
  flip_sq : Function.Involutive flip
  base_flip : ∀ f, base (flip f) = base f
  head_third : ∀ f, base (swap (flip (swap f))) = base (swap (flip f))
  tri_flip : ∀ f, tri (flip f) = tri f
  tri_swap : ∀ f, tri (swap f) = tri f
  edge_swap : ∀ {f g}, edge f = edge g → edge (swap f) = edge (swap g)
  edge_base : ∀ {f g}, edge f = edge g → base f = base g
  side_edge : ∀ {f g}, edge f = edge g → side f = side g
  side_flip : ∀ f, side (flip f) = -side f
  side_sq : ∀ f, (side f)^2 = 1
  distinct : ∀ f, base f ≠ base (swap f)
  covered : Function.Surjective base

namespace Flags
variable (G : Flags F V E T)
def head (f : F) := G.base (G.swap f)
@[simp] theorem swap_swap (f : F) : G.swap (G.swap f) = f := G.swap_sq f
@[simp] theorem flip_flip (f : F) : G.flip (G.flip f) = f := G.flip_sq f
@[simp] theorem head_swap (f : F) : G.head (G.swap f) = G.base f := by simp [head]
theorem head_edge {f g : F} (h : G.edge f = G.edge g) : G.head f = G.head g :=
  G.edge_base (G.edge_swap h)

def Panel (b : F → ℝ) : Prop := ∀ ⦃f g⦄, G.edge f = G.edge g → b f = b g

variable [Fintype F]
def star (v : V) := univ.filter fun f => G.base f = v
def avg (v : V) (f : F → ℝ) := 𝔼 i ∈ G.star v, f i
def μ (v : V) : ℝ := (G.star v).card / (Fintype.card F : ℝ)

@[simp] theorem mem_star {v : V} {f : F} : f ∈ G.star v ↔ G.base f = v := by simp [star]
theorem star_pos (v : V) : (G.star v).Nonempty := by
  obtain ⟨i,h⟩ := G.covered v
  exact ⟨i,G.mem_star.mpr h⟩
theorem μ_nn (v : V) : 0 ≤ G.μ v := by unfold μ; positivity

theorem avg_flip (v : V) (f : F → ℝ) : G.avg v (fun i => f (G.flip i)) = G.avg v f := by
  apply expect_bij (fun i _ => G.flip i)
  · simp [G.base_flip]
  · intros; rfl
  · exact fun i _ j _ h => G.flip.injective h
  · intro i hi
    refine ⟨G.flip i,?_,by simp⟩
    simpa only [G.mem_star,G.base_flip] using hi

theorem avg_zero (v : V) : G.avg v G.side = 0 := by
  have h := G.avg_flip v G.side
  simp only [avg,G.side_flip,expect_neg_distrib] at h
  unfold avg
  linarith

theorem swap_expect (f : F → ℝ) : (𝔼 i, f (G.swap i)) = 𝔼 i, f i :=
  Fintype.expect_equiv G.swap _ _ (fun _ => rfl)

variable [Fintype V]

theorem tower (f : F → ℝ) : (∑ v, G.μ v * G.avg v f) = 𝔼 i, f i := by
  unfold μ avg
  simp only [div_mul_eq_mul_div,card_mul_expect,← sum_div,star,Fintype.expect_eq_sum_div_card]
  exact congrArg (fun x : ℝ => x / Fintype.card F) (sum_fiberwise univ G.base f)

theorem tower_mul (g : V → ℝ) (f : F → ℝ) :
    (∑ v, G.μ v * (g v * G.avg v f)) = 𝔼 i, g (G.base i) * f i := by
  rw [← G.tower]
  apply sum_congr rfl
  intro v _
  unfold avg
  rw [mul_expect]
  congr 1
  apply expect_congr rfl
  intro i hi
  rw [G.mem_star.mp hi]

theorem tower_base (g : V → ℝ) : (∑ v, G.μ v * g v) = 𝔼 i, g (G.base i) := by
  simpa only [avg,expect_const (G.star_pos _),mul_one] using G.tower_mul g (fun _ => 1)

end Flags
end LinearTest.Repair
