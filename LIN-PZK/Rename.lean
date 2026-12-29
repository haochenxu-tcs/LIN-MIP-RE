import LinearTest.Game
import Sampling
import Simulation

/-!
# Renaming finite linear games

The numbering of the public lists can depend on the implementation. An
isomorphism preserves the ordered incidence lists, their parity bits and
the law of an entire fair row tape. It is enough to use one such isomorphism
per input. No strategy or simulator uses an inverse of a row sampler.
-/

noncomputable section
namespace PZK
open LinearTest.Game PZK.Sampling
open scoped BigOperators

structure Rename (G U : LCS) where
  row : Fin G.rows ≃ Fin U.rows
  var : Fin G.vars ≃ Fin U.vars
  tape : G.tape = U.tape
  arity : ∀ r, G.arity r = U.arity (row r)
  rhs : ∀ r, G.rhs r = U.rhs (row r)
  port : ∀ r i, var (G.port r i) = U.port (row r) (Fin.cast (arity r) i)
  coins : Tape G.tape ≃ Tape U.tape
  draw : ∀ t, row (G.draw t) = U.draw (coins t)

namespace Rename
variable {G U : LCS} (e : Rename G U)

include e in
theorem rows_eq : G.rows = U.rows := by
  simpa only [Fintype.card_fin] using Fintype.card_congr e.row

include e in
theorem vars_eq : G.vars = U.vars := by
  simpa only [Fintype.card_fin] using Fintype.card_congr e.var

theorem port_of {r : Fin G.rows} {s : Fin U.rows} (hr : e.row r = s)
    {i : Fin (G.arity r)} {j : Fin (U.arity s)} (hi : i.val = j.val) :
    e.var (G.port r i) = U.port s j := by
  subst s
  exact (e.port r i).trans (congrArg (U.port _) (Fin.ext hi))

def symm : Rename U G where
  row := e.row.symm
  var := e.var.symm
  tape := e.tape.symm
  arity s := by rw [e.arity, e.row.apply_symm_apply]
  rhs s := by rw [e.rhs, e.row.apply_symm_apply]
  port s j := by
    apply e.var.injective
    rw [e.var.apply_symm_apply]
    exact (e.port_of (e.row.apply_symm_apply s) rfl).symm
  coins := e.coins.symm
  draw t := by
    apply e.row.injective
    rw [e.row.apply_symm_apply, e.draw, e.coins.apply_symm_apply]

def refl (G : LCS) : Rename G G where
  row := Equiv.refl _
  var := Equiv.refl _
  tape := rfl
  arity _ := rfl
  rhs _ := rfl
  port _ _ := rfl
  coins := Equiv.refl _
  draw _ := rfl

include e in
theorem surj (h : Function.Surjective G.draw) : Function.Surjective U.draw := by
  intro s
  obtain ⟨r,rfl⟩ := e.row.surjective s
  obtain ⟨t,rfl⟩ := h r
  exact ⟨e.coins t, (e.draw t).symm⟩

include e in
theorem covered (h : ∀ v, ∃ r i, G.port r i = v) : ∀ v, ∃ r i, U.port r i = v := by
  intro v
  obtain ⟨u,rfl⟩ := e.var.surjective v
  obtain ⟨r,i,rfl⟩ := h u
  exact ⟨e.row r,_,(e.port r i).symm⟩

include e in
theorem pin (h : ∃ r, G.arity r = 1) : ∃ r, U.arity r = 1 := by
  obtain ⟨r,hr⟩ := h
  exact ⟨e.row r,(e.arity r).symm.trans hr⟩

include e in
theorem arityFour (h : ArityFour G) : ArityFour U := by
  intro s
  obtain ⟨r,rfl⟩ := e.row.surjective s
  rw [← e.arity]
  exact h r

private theorem moveShape {V W H : Type} (f : V ≃ W) {n m : ℕ} (h : n = m)
    (p : Fin n → V) (q : Fin m → W) (hp : ∀ i, f (p i) = q (Fin.cast h i))
    {ℓ : V → H → Bool} {z : V} {b : Bool} (hs : Simulation.Shape ℓ z p b) :
    Simulation.Shape (ℓ ∘ f.symm) (f z) q b := by
  subst m
  have eq : q = f ∘ p := funext fun i => (hp i).symm
  subst q
  cases hs with
  | pin p hz => exact .pin _ (congrArg f hz)
  | triple p t hinj hz he =>
    refine .triple _ _ (f.injective.comp hinj) (congrArg f hz) ?_
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    exact he

theorem shaped {H : Type} {ℓ : Fin G.vars → H → Bool} {z : Fin G.vars}
    (shape : ∀ r, Simulation.Shape ℓ z (G.port r) (G.rhs r)) :
    ∀ r, Simulation.Shape (ℓ ∘ e.var.symm) (e.var z) (U.port r) (U.rhs r) := by
  intro s
  obtain ⟨r,rfl⟩ := e.row.surjective s
  rw [← e.rhs]
  exact moveShape e.var (e.arity r) _ _ (e.port r) (shape r)

private def changeArity {D : Type} [Fintype D] [DecidableEq D]
    {n m : ℕ} (h : n = m) (A : POVM D (Fin m → Bool)) : POVM D (Fin n → Bool) :=
  h.symm ▸ A

/-- Renaming the questions leaves the local Hilbert spaces and state unchanged. -/
def pull (S : Strategy U) : Strategy G where
  aliceDim := S.aliceDim
  bobDim := S.bobDim
  alicePos := S.alicePos
  bobPos := S.bobPos
  state := S.state
  alice r := changeArity (e.arity r) (S.alice (e.row r))
  bob v := S.bob (e.var v)

private def localScore {D E : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
    (ρ : State (D × E)) {n : ℕ} (A : POVM D (Fin n → Bool))
    (B : Fin n → POVM E Bool) (b : Bool) : ℝ :=
  𝔼 i, win ρ A (B i) (fun a c => (parity a == b) && (a i == c))

private theorem localScore_cast {D E : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
    (ρ : State (D × E)) {n m : ℕ} (h : n = m) (A : POVM D (Fin m → Bool))
    (B : Fin m → POVM E Bool) (b : Bool) :
    localScore ρ (changeArity h A) (B ∘ Fin.cast h) b = localScore ρ A B b := by
  subst m
  rfl

theorem rowWin_pull (S : Strategy U) (r : Fin G.rows) :
    rowWin (e.pull S) r = rowWin S (e.row r) := by
  change localScore S.state (changeArity (e.arity r) (S.alice (e.row r)))
    (fun i => S.bob (e.var (G.port r i))) (G.rhs r) = _
  simp only [e.port, e.rhs]
  exact localScore_cast S.state (e.arity r) (S.alice (e.row r))
    (fun i => S.bob (U.port (e.row r) i)) (U.rhs (e.row r))

theorem score_pull (S : Strategy U) : score (e.pull S) = score S := by
  unfold score
  apply Fintype.expect_equiv e.coins
  intro t
  rw [e.rowWin_pull, e.draw]

include e in
theorem perfect (h : attained G) : attained U := by
  obtain ⟨S,hS⟩ := h
  exact ⟨e.symm.pull S, (e.symm.score_pull S).trans hS⟩

include e in
theorem value_eq : value G = value U := by
  apply le_antisymm
  · apply value_le.mpr
    intro S
    rw [← e.symm.score_pull S]
    exact value_le.mp le_rfl _
  · apply value_le.mpr
    intro S
    rw [← e.score_pull S]
    exact value_le.mp le_rfl _

end Rename
end PZK
