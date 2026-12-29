import Sequential
import Incidence
import SharePorts
import Finite

/-!
# A strategy for the original game from the measured shares

An Alice measurement is fixed once per original row. A Bob measurement is
fixed once per variable, even if that variable occurs at different ports.
The state and all local effects are chosen before the verifier tape.
-/

noncomputable section
namespace PZK.Sequential
open LinearTest LinearTest.Game Matrix Finset PZK.Operators PZK.Projective PZK.Blocks PZK.Shares
open scoped Matrix ComplexOrder BigOperators Classical
attribute [local instance] Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace
variable (G : LCS) (h : ArityFour G)
variable {m : Type} [Fintype m] [DecidableEq m] (M : MatrixData (game G h) m)

def normalized := M.toReflection (fun q => (game G h).width q)

def rowUnit (r : Support G) (i : Ix G r) : Matrix.unitaryGroup m ℂ :=
  let q : Row G := some ⟨r, .inl i⟩
  M.A (rowCode G q) (Fin.cast (codeWidth G h q) (1 : Fin 4))

def colUnit (v : Fin G.vars) (t : Fin 5) : Matrix.unitaryGroup m ℂ :=
  M.Y (variableCode G v t)

theorem row_reflection (r : Support G) (i : Ix G r) :
    Measurement.Reflection (rowUnit G h M r i).val :=
  Disagreement.as_reflection (M.aInv _ _)

theorem col_reflection (v : Fin G.vars) (t : Fin 5) :
    Measurement.Reflection (colUnit G h M v t).val :=
  Disagreement.as_reflection (M.bInv _)

def aliceRaw (r : Support G) : POVM m (Bits (5 * G.arity r.val)) :=
  sequence (fun i => Measurement.proj_pvm (row_reflection G h M r i))

def bobRaw (v : Fin G.vars) : POVM m (Bits 5) :=
  sequence (fun t => Measurement.bob_pvm (col_reflection G h M v t))

/-- A valid default for source rows that are never sampled. -/
def fallback (r : Fin G.rows) : POVM m (Answer G r) where
  effect x := if x = (fun _ => false) then 1 else 0
  positive x := by split; exact PosSemidef.one; exact PosSemidef.zero
  complete := by simp

def alice (r : Fin G.rows) : POVM m (Answer G r) :=
  if hr : r ∈ Set.range G.draw then report (aliceRaw G h M ⟨r,hr⟩) collect
  else fallback G r

def bob (v : Fin G.vars) : POVM m Bool := report (bobRaw G h M v) parity

def localBlock (r : Support G) := block G h (normalized G h M) r

theorem alice_branch (r : Support G) (a : Bits (5 * G.arity r.val)) :
    (localBlock G h M r).ξ a =
      kraus (fun i => Measurement.proj (rowUnit G h M r i).val) a * M.D :=
  action_left (fun i => (rowUnit G h M r i).val) a M.D

theorem bob_branch (r : Support G) (i : Fin (G.arity r.val)) (b : Bits 5) (v : Mat m) :
    (localBlock G h M r).L (slot i) b v =
      v * (kraus (fun t => Measurement.bob (colUnit G h M (G.port r.val i) t).val) b)ᵀ := by
  have he : (localBlock G h M r).B =
      fun j => right (M.Y (share G r j)).val := rfl
  unfold Branches.Block.L
  rw [he]
  simp_rw [colUnit, at_port]
  exact action_right (fun t => (M.Y (share G r (slot i t))).val) b v

theorem joint (r : Support G) (i : Fin (G.arity r.val))
    (a : Bits (5 * G.arity r.val)) (b : Bits 5) :
    born (BornSchmidt.pureState M.D M.unit) (aliceRaw G h M r) (bobRaw G h M (G.port r.val i))
      a b = (localBlock G h M r).weight a (slot i) b := by
  unfold aliceRaw bobRaw Branches.Block.weight
  rw [sequence_born, bob_branch, alice_branch]
  rfl

theorem incidence_loss (r : Support G) (i : Fin (G.arity r.val)) :
    1 - win (BornSchmidt.pureState M.D M.unit) (alice G h M r.val)
      (bob G h M (G.port r.val i)) (accepts (G := G) r.val i) =
      (localBlock G h M r).rejection (slot i) := by
  rw [alice, dif_pos r.property, bob, report_loss]
  apply Finset.sum_congr rfl
  rintro ⟨a,b⟩ _
  have hc : accepts (G := G) r.val i (collect a) (parity b) = true ↔
      (localBlock G h M r).Accept a (slot i) b := accepts_iff G r.val i a b
  simp only [hc, joint G h M r i]

/-- The rejection bound holds for a single physical strategy of the source
game, with a shared pure state and one POVM for each public question. -/
theorem recovered :
    ∃ S : Strategy G, 1 - score S ≤
      256 * Branches.C₀ * (𝔼 t, M.loss ((game G h).draw t)) := by
  obtain ⟨S,hw⟩ := Projective.realize G M.positive (BornSchmidt.pureState M.D M.unit)
    (alice G h M) (bob G h M)
  refine ⟨S, ?_⟩
  have row (r : Support G) :
      1 - rowWin S r.val = 𝔼 i, (localBlock G h M r).rejection (slot i) := by
    haveI : NeZero (G.arity r.val) := ⟨(G.positive _).ne'⟩
    rw [rowWin, ← Fintype.expect_const (ι := Fin (G.arity r.val)) (1 : ℝ),
      ← Finset.expect_sub_distrib]
    apply Finset.expect_congr rfl
    intro i _
    rw [hw]
    exact incidence_loss G h M r i
  have he : 1 - score S = 𝔼 t, 𝔼 i, (localBlock G h M (base G t)).rejection (slot i) := by
    simp_rw [← row]
    rw [Finset.expect_sub_distrib, Fintype.expect_const]
    rfl
  rw [he]
  exact aggregate G h (normalized G h M) (fun _ i => slot i)

end PZK.Sequential
