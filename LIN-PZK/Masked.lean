import Mix
import Simulation

/-! One strategy, with the random register fixed before the two questions. -/
noncomputable section
namespace PZK
open LinearTest.Game Finset Simulation
open scoped BigOperators

private theorem exchange {X I : Type} [Fintype X] [Fintype I]
    (f : X → I → ℝ) : (∑ x, 𝔼 i, f x i) = 𝔼 i, ∑ x, f x i := by
  simp only [Fintype.expect_eq_sum_div_card, ← Finset.sum_div]
  rw [Finset.sum_comm]

def flipBit (t : Bool) : Equiv.Perm Bool where
  toFun b := b ^^ t
  invFun b := b ^^ t
  left_inv b := by simp [Bool.xor_assoc]
  right_inv b := by simp [Bool.xor_assoc]

def flipWord {n : ℕ} (t : Fin n → Bool) : Equiv.Perm (Fin n → Bool) where
  toFun a i := a i ^^ t i
  invFun a i := a i ^^ t i
  left_inv a := by funext i; simp [Bool.xor_assoc]
  right_inv a := by funext i; simp [Bool.xor_assoc]

variable {G : LCS} {H : Type} [Fintype H]

theorem masked_strategy (S : Strategy G) (ℓ : Fin G.vars → H → Bool) :
    ∃ T : Strategy G, ∀ r u (F : Answer G r → Bool → ℝ),
      (∑ a, ∑ b, born T.state (T.alice r) (T.bob u) a b * F a b) =
        𝔼 f : Form H, ∑ a, ∑ b, born S.state (S.alice r) (S.bob u) a b *
          F (fun i => a i ^^ f (ℓ (G.port r i))) (b ^^ f (ℓ u)) := by
  classical
  let α (r : Fin G.rows) (f : Form H) := flipWord fun i => f (ℓ (G.port r i))
  let β (u : Fin G.vars) (f : Form H) := flipBit (f (ℓ u))
  obtain ⟨T,hT⟩ := Mix.realize S α β
  refine ⟨T,fun r u F => ?_⟩
  simp only [hT, Finset.expect_mul, exchange]
  apply Finset.expect_congr rfl
  intro f _
  apply Fintype.sum_equiv (α r f)
  intro a
  apply Fintype.sum_equiv (β u f)
  intro b
  change _ = _ * F ((α r f).symm (α r f a)) ((β u f).symm (β u f b))
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-- Exact distribution of a simulator with a given finite, uniform coin space. -/
def Exact {I : Type} [Fintype I] (S : Strategy G)
    (sim : ∀ r : Fin G.rows, Fin G.vars → I → Answer G r × Bool) : Prop :=
  ∀ r u a b, born S.state (S.alice r) (S.bob u) a b =
    𝔼 c, if sim r u c = (a,b) then (1 : ℝ) else 0

def rule (G : LCS) (z : Fin G.vars) (r : Fin G.rows) (u : Fin G.vars) :
    Coins → Answer G r × Bool := simulate z u (G.port r) (G.rhs r)

/-- Testing all real-valued functions implies pointwise equality, and also
perfect acceptance if the simulated answers always win on incidences. -/
theorem exact_of_tests {I : Type} [Fintype I] [Nonempty I] (S : Strategy G)
    (sim : ∀ r : Fin G.rows, Fin G.vars → I → Answer G r × Bool)
    (dist : ∀ r u (F : Answer G r → Bool → ℝ),
      (∑ a, ∑ b, born S.state (S.alice r) (S.bob u) a b * F a b) =
        𝔼 c, F (sim r u c).1 (sim r u c).2)
    (passes : ∀ r i c, let o := sim r (G.port r i) c
      accepts (G := G) r i o.1 o.2 = true) :
    score S = 1 ∧ Exact S sim := by
  constructor
  · have h (r : Fin G.rows) (i : Fin (G.arity r)) :
        win S.state (S.alice r) (S.bob (G.port r i)) (accepts (G := G) r i) = 1 := by
      have w := dist r (G.port r i) (fun a b =>
          if accepts (G := G) r i a b then 1 else 0)
      simpa only [win, passes r i, if_true, Fintype.expect_const, mul_ite, mul_one, mul_zero] using w
    have hw (r : Fin G.rows) : rowWin S r = 1 := by
      haveI : NeZero (G.arity r) := ⟨(G.positive r).ne'⟩
      simp only [rowWin,h, Fintype.expect_const]
    simp only [score,hw,Fintype.expect_const]
  · intro r u a b
    have w := dist r u (fun x y => if x = a then if y = b then 1 else 0 else 0)
    simpa [mul_ite, Prod.ext_iff, ← ite_and, ite_and] using w

end PZK
