import PublicNames
import Effective
import Masked
import TapeBound

/-!
# Uniform verification, public question names and classical simulation

The direct representation uses the reference stack programs for the numerical
table. The second representation evaluates a fixed finite table of expressions
on one clocked source row and its ports. It uses a polynomially bounded scan of
all tapes to implement the representative indices of Canon.Sampler. Thus the
expressions' intermediate codes are private. Only the representative of a
row or a tape-port pair is sent. The two representations use the same
finite-dimensional density-matrix and POVM semantics.

In both representations a simulator can inspect the verifier's public
row record. A fixed finite output table suffices for the lower inclusion.
The general case allows a separate clocked program with a polynomial tape.
-/
noncomputable section
namespace PZK
open LinearTest LinearTest.Game Simulation
open scoped BigOperators

/-- A uniform implementation with compressed questions. A witness of SameDraw
only identifies the finite probability spaces. It is never evaluated by the
verifier. PublicNames certifies the indexing for arbitrary pairs of questions. -/
structure Indexed (F : Family) where
  base : Family
  uniform : Uniform base
  width : ∀ x, ArityFour (base x)
  table : Table
  sampler : Word → Canon.Sampler
  compile : ∀ x, Compiled table (base x) (width x) (sampler x)
  poly : ∃ C D : ℕ, ∀ x, 2 ^ (sampler x).tape ≤ C * (x.length + 1) ^ D
  same : ∀ x, SameDraw (sampler x).game (F x) PUnit PUnit
  public : ∀ x, PublicNames (sampler x) (F x) (same x)

/-- A direct joint sampler may use the tape also for the choice of incidence.
This permits ternary equations when their row masses permit exact dyadic
sampling. The equality tests the entire distribution on incidences. -/
def Joint (F : Family) : Prop :=
  ∃ f, PolyStack.Computes f ∧ ∀ x,
    let G := F x
    ∃ k : ∀ t : Sampling.Tape G.tape, Fin (G.arity (G.draw t)),
    (∀ t, (f x (Flat.bitsEquiv _ t).val 0).length = (k t).val) ∧
    ∀ g : (r : Fin G.rows) → Fin (G.arity r) → ℝ,
      (𝔼 t, g (G.draw t) (k t)) = 𝔼 t, 𝔼 i, g (G.draw t) i

def OneFour (F : Family) : Prop :=
  ∀ x r, (F x).arity r = 1 ∨ (F x).arity r = 4

/-- Either use the displayed joint sampler or use the low one or two bits
of a fresh two-bit tape (or ignore it for a singleton). -/
def Fair (F : Family) : Prop :=
  Joint F ∨ ∀ x r, (F x).arity r = 1 ∨ (F x).arity r = 2 ∨ (F x).arity r = 4

inductive Verifier (F : Family)
  | direct (program : Uniform F) (fair : Fair F)
  | indexed (program : Indexed F) (width : OneFour F)

namespace Verifier
variable {F : Family}

def aliceName (V : Verifier F) (x : Word) (r : Fin (F x).rows) : ℕ :=
  match V with
  | .direct _ _ => r.val
  | .indexed P _ => ((P.public x).row r).val

def bobName (V : Verifier F) (x : Word) (u : Fin (F x).vars) : ℕ :=
  match V with
  | .direct _ _ => u.val
  | .indexed P _ => ((P.public x).col u).val

def aliceBits (V : Verifier F) (x : Word) : ℕ :=
  match V with
  | .direct _ _ => qA (F x)
  | .indexed P _ => (P.sampler x).tape

def bobBits (V : Verifier F) (x : Word) : ℕ :=
  match V with
  | .direct _ _ => qB (F x)
  | .indexed P _ => (P.sampler x).tape + 2

def questions (V : Verifier F) (x : Word) := max (V.aliceBits x) (V.bobBits x)

theorem question_bound (V : Verifier F) (x : Word) : V.questions x ≤ cost (F x) := by
  cases V with
  | direct => exact le_max_left _ _
  | indexed P =>
    simp only [questions,aliceBits,bobBits,(P.public x).tape,cost]
    omega

theorem names (V : Verifier F) (x : Word) :
    Function.Injective (V.aliceName x) ∧ Function.Injective (V.bobName x) ∧
    (∀ r, V.aliceName x r < 2 ^ V.aliceBits x) ∧
    (∀ u, V.bobName x u < 2 ^ V.bobBits x) := by
  cases V with
  | direct =>
    exact ⟨Fin.val_injective,Fin.val_injective,
      fun r => r.isLt.trans_le (Nat.le_pow_clog (by decide) _),
      fun u => u.isLt.trans_le (Nat.le_pow_clog (by decide) _)⟩
  | indexed P =>
    refine ⟨Fin.val_injective.comp (P.public x).row_inj,
      Fin.val_injective.comp (P.public x).col_inj,
      fun r => ((P.public x).row r).isLt,fun u => ?_⟩
    simpa only [bobName,bobBits,pow_add,mul_comm,show (2:ℕ)^2 = 4 from rfl] using
      ((P.public x).col u).isLt

theorem upper (V : Verifier F) {s : ℝ} {L : Language} (hs : s < 1)
    (yes : ∀ x, L x → attained (F x)) (no : ∀ x, ¬ L x → value (F x) ≤ s) :
    REPred L := by
  cases V with
  | direct u => exact u.upper hs yes no
  | indexed P =>
    have eff := compiled_effective P.uniform P.width P.table P.sampler P.compile
    exact Flat.lin_upper eff.access hs (fun x hx => (P.same x).attained.mpr (yes x hx))
      (fun x hx => (P.same x).value.trans_le (no x hx))

end Verifier

/-- The general probabilistic simulator gets the input, a pair of public
questions and a padded random tape. The first four bits of its output are
Alice's (truncated to the arity), and the fifth is Bob's. -/
structure ClassicalProgram where
  machine : PolyStack.Machine
  C : ℕ
  D : ℕ
  R : ℕ
  E : ℕ

/-- A finite postprocessor sees only the arity, parity, port comparisons,
and three fair bits. An implementation with a clocked machine is also allowed. -/
inductive Simulator
  | localRule (out : ∀ n : ℕ, n ≤ 4 → Bool → (Fin n → Bool) → Coins → (Fin n → Bool) × Bool)
  | general (P : ClassicalProgram)

namespace Simulator

def extra (S : Simulator) (x : Word) : ℕ :=
  match S with
  | localRule _ => 0
  | general P => PolyStack.budget P.R P.E x

abbrev Seed (S : Simulator) (x : Word) := Sampling.Tape (S.extra x) × Coins

def answer {F : Family} (S : Simulator) (V : Verifier F) (h : ∀ x, ArityFour (F x))
    (x : Word) (r : Fin (F x).rows) (u : Fin (F x).vars)
    (c : S.Seed x) : Answer (F x) r × Bool :=
  match S with
  | localRule out => out _ (h x r) ((F x).rhs r)
      (fun i => decide (V.bobName x ((F x).port r i) = V.bobName x u)) c.2
  | general P =>
    let m := Nat.pair (V.aliceName x r) (V.bobName x u)
    let o := P.machine.run P.C P.D x (Flat.bitsEquiv _ c.1).val m
    let bit j := decide (o[j]?.getD 0 % 2 = 1)
    (fun i => bit i.val,bit 4)

def three : Simulator := localRule fun _ _ t hit c =>
  (alice t c, if ∃ i, hit i = true then decide (∃ i, hit i = true ∧ alice t c i = true)
    else c.2.2)

/-- Every transformed row contains the zero pin, so the comparison table
can handle the pin without ever reconstructing a mask or a strategy. -/
theorem three_answer {F : Family} (V : Verifier F) (h : ∀ x, ArityFour (F x))
    (x : Word) {H : Type} {ℓ : Fin (F x).vars → H → Bool} {z : Fin (F x).vars}
    (shape : ∀ r, Shape ℓ z ((F x).port r) ((F x).rhs r))
    (r : Fin (F x).rows) (u : Fin (F x).vars) (c : three.Seed x) :
    three.answer V h x r u c = rule (F x) z r u c.2 := by
  have hp : ∃ i, (F x).port r i = z := by
    have generic {n : ℕ} {p : Fin n → Fin (F x).vars} {b : Bool}
        (hs : Shape ℓ z p b) : ∃ i, p i = z := by
      cases hs with
      | pin _ he => exact ⟨0,he⟩
      | triple _ _ _ he => exact ⟨3,he⟩
    exact generic (shape r)
  have hi := (V.names x).2.1
  simp only [three,answer,decide_eq_true_eq,hi.eq_iff,rule,simulate]
  by_cases e : u = z
  · obtain ⟨i,hi'⟩ := hp
    subst u
    rw [if_pos ⟨i,hi'⟩, if_pos rfl]
    have hn : ¬ ∃ j, (F x).port r j = z ∧ alice ((F x).rhs r) c.2 j = true := by
      rintro ⟨j,hj,he⟩
      rw [alice_pad (shape r) c.2 j hj] at he
      contradiction
    simp [hn]
  · rw [if_neg e]

theorem three_exact {F : Family} (V : Verifier F) (h : ∀ x, ArityFour (F x))
    (x : Word) {H : Type} {ℓ : Fin (F x).vars → H → Bool} {z : Fin (F x).vars}
    (shape : ∀ r, Shape ℓ z ((F x).port r) ((F x).rhs r))
    (T : Strategy (F x)) (he : Exact T (rule (F x) z)) :
    Exact T (three.answer V h x) := by
  intro r u a b
  rw [he]
  simp only [three_answer V h x shape]
  symm
  rw [← Finset.univ_product_univ,Finset.expect_product]
  exact Fintype.expect_const (ι := Sampling.Tape 0) _
end Simulator

end PZK
