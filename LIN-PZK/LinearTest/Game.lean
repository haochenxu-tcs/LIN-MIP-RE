import LinearTest.HilbertSchmidt
import Mathlib.Data.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Binary constraint–variable games

Semantic target for P Theorem 1.1. The sampler uses a bounded fair tape.
Questions with the same row index use the same Alice measurement. Bob sees
only a variable index. The definition admits all positive finite local
dimensions, mixed states, and POVMs. The arity and incidence law are explicit.
No computability, running time, or game construction is asserted here.
-/
noncomputable section
namespace LinearTest.Game
open Matrix Finset Filter
open scoped Matrix Kronecker ComplexOrder BigOperators Topology

structure LCS where
  tape : ℕ
  rows : ℕ
  vars : ℕ
  draw : (Fin tape → Bool) → Fin rows
  arity : Fin rows → ℕ
  positive : ∀ r, 0 < arity r
  maxArity : ℕ
  width : ∀ r, arity r ≤ maxArity
  port : (r : Fin rows) → Fin (arity r) → Fin vars
  distinct : ∀ r, Function.Injective (port r)
  rhs : Fin rows → Bool

/-- The output arity condition in P Theorem 1.1. -/
def ArityFour (G : LCS) : Prop := ∀ r, G.arity r ≤ 4

abbrev Answer (G : LCS) (r : Fin G.rows) := Fin (G.arity r) → Bool

def parity {k : ℕ} (a : Fin k → Bool) : Bool := decide ((∑ i, (a i).toNat) % 2 = 1)

def accepts {G : LCS} (r : Fin G.rows) (i : Fin (G.arity r)) (a : Answer G r) (b : Bool) :
    Bool := (parity a == G.rhs r) && (a i == b)

structure POVM (D X : Type) [Fintype D] [DecidableEq D] [Fintype X] where
  effect : X → Matrix D D ℂ
  positive : ∀ x, (effect x).PosSemidef
  complete : ∑ x, effect x = 1

structure State (D : Type) [Fintype D] where
  density : Matrix D D ℂ
  positive : density.PosSemidef
  trace_one : density.trace = 1

structure Strategy (G : LCS) where
  aliceDim : ℕ
  bobDim : ℕ
  alicePos : 0 < aliceDim
  bobPos : 0 < bobDim
  state : State (Fin aliceDim × Fin bobDim)
  alice : (r : Fin G.rows) → POVM (Fin aliceDim) (Answer G r)
  bob : Fin G.vars → POVM (Fin bobDim) Bool

section Born
variable {D E X Y : Type} [Fintype D] [Fintype E] [DecidableEq D] [DecidableEq E]
  [Fintype X] [Fintype Y]

def born (ρ : State (D × E)) (A : POVM D X) (B : POVM E Y) (x : X) (y : Y) : ℝ :=
  (ρ.density * (A.effect x ⊗ₖ B.effect y)).trace.re

omit [DecidableEq D] [DecidableEq E] in
private theorem tensor_pos {A : Matrix D D ℂ} {B : Matrix E E ℂ}
    (ha : A.PosSemidef) (hb : B.PosSemidef) : (A ⊗ₖ B).PosSemidef := by
  rw [posSemidef_iff_eq_transpose_mul_self] at ha hb ⊢
  obtain ⟨a, rfl⟩ := ha
  obtain ⟨b, rfl⟩ := hb
  refine ⟨a ⊗ₖ b, ?_⟩
  have h : (a ⊗ₖ b)ᴴ = aᴴ ⊗ₖ bᴴ := by
    ext ⟨i,j⟩ ⟨k,l⟩
    simp [kronecker_apply, mul_comm]
  rw [h, mul_kronecker_mul]

theorem born_nonneg (ρ : State (D × E)) (A : POVM D X) (B : POVM E Y) (x : X) (y : Y) :
    0 ≤ born ρ A B x y := by
  obtain ⟨a, ha⟩ := posSemidef_iff_eq_transpose_mul_self.mp ρ.positive
  obtain ⟨b, hb⟩ := posSemidef_iff_eq_transpose_mul_self.mp
    (tensor_pos (A.positive x) (B.positive y))
  have h : (aᴴ * a * (bᴴ * b)).trace = ((a * bᴴ)ᴴ * (a * bᴴ)).trace := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, ← Matrix.mul_assoc,
      trace_mul_comm _ b]
    simp only [Matrix.mul_assoc]
  rw [born, ha, hb, h, ← HS.sq_trace]
  exact sq_nonneg _

theorem born_total (ρ : State (D × E)) (A : POVM D X) (B : POVM E Y) :
    ∑ x, ∑ y, born ρ A B x y = 1 := by
  have h : (∑ x, ∑ y, A.effect x ⊗ₖ B.effect y) = 1 := by
    calc
      _ = (∑ x, A.effect x) ⊗ₖ (∑ y, B.effect y) := by
        ext ⟨i,j⟩ ⟨k,l⟩
        simp only [Matrix.sum_apply, kronecker_apply, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
      _ = _ := by rw [A.complete, B.complete, one_kronecker_one]
  simp only [born, ← Complex.re_sum, ← Matrix.trace_sum, ← Finset.mul_sum, h,
    Matrix.mul_one, ρ.trace_one, Complex.one_re]

def win (ρ : State (D × E)) (A : POVM D X) (B : POVM E Y) (p : X → Y → Bool) : ℝ :=
  ∑ x, ∑ y, if p x y then born ρ A B x y else 0

theorem win_bounds (ρ : State (D × E)) (A : POVM D X) (B : POVM E Y) (p : X → Y → Bool) :
    0 ≤ win ρ A B p ∧ win ρ A B p ≤ 1 := by
  constructor
  · apply sum_nonneg
    intro x _
    apply sum_nonneg
    intro y _
    split
    · exact born_nonneg _ _ _ _ _
    · exact le_rfl
  · rw [← born_total ρ A B]
    apply sum_le_sum
    intro x _
    apply sum_le_sum
    intro y _
    split
    · exact le_rfl
    · exact born_nonneg _ _ _ _ _

end Born

variable {G : LCS}

def rowWin (S : Strategy G) (r : Fin G.rows) : ℝ :=
  𝔼 i, win S.state (S.alice r) (S.bob (G.port r i)) (accepts (G := G) r i)

def score (S : Strategy G) : ℝ := 𝔼 t, rowWin S (G.draw t)

theorem score_bounds (S : Strategy G) : 0 ≤ score S ∧ score S ≤ 1 := by
  constructor
  · exact expect_nonneg fun _ _ => expect_nonneg fun _ _ => (win_bounds _ _ _ _).1
  · apply expect_le univ_nonempty
    intro t _
    haveI : NeZero (G.arity (G.draw t)) := ⟨(G.positive _).ne'⟩
    exact expect_le univ_nonempty fun _ _ => (win_bounds _ _ _ _).2

def deterministic {X : Type} [Fintype X] [DecidableEq X] (x : X) : POVM (Fin 1) X where
  effect y := if y = x then 1 else 0
  positive y := by
    split
    · exact PosSemidef.one
    · exact PosSemidef.zero
  complete := by simp

def baseline (G : LCS) : Strategy G where
  aliceDim := 1
  bobDim := 1
  alicePos := Nat.zero_lt_one
  bobPos := Nat.zero_lt_one
  state := ⟨1, PosSemidef.one, by simp⟩
  alice _ := deterministic (fun _ => false)
  bob _ := deterministic false

def value (G : LCS) : ℝ := sSup (Set.range (score (G := G)))

def attained (G : LCS) : Prop := ∃ S : Strategy G, score S = 1

theorem value_le {s : ℝ} : value G ≤ s ↔ ∀ S : Strategy G, score S ≤ s := by
  have hne : (Set.range (score (G := G))).Nonempty := ⟨_, baseline G, rfl⟩
  have hb : BddAbove (Set.range (score (G := G))) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨S, rfl⟩
    exact (score_bounds S).2
  constructor
  · exact fun h S => (le_csSup hb (Set.mem_range_self S)).trans h
  · intro h
    apply csSup_le hne
    rintro _ ⟨S, rfl⟩
    exact h S

theorem attained_value (h : attained G) : value G = 1 := by
  obtain ⟨S, hs⟩ := h
  exact le_antisymm (value_le.mpr fun T => (score_bounds T).2)
    (hs ▸ value_le.mp (le_refl (value G)) S : 1 ≤ value G)

theorem above_threshold {q : ℝ} : q < value G ↔ ∃ S : Strategy G, q < score S := by
  simp only [← not_le, value_le, not_forall]

end LinearTest.Game
