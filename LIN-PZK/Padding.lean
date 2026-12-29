import Completeness

/-!
## Extending to all binary question strings (§10.4)

An `LCS` uses ordinal question indices and bit widths computed from their counts.
Here the two alphabets are enlarged to all bit strings of those widths. A string
above the last valid index is interpreted as the chosen default on that side.
This changes neither the attainable score set nor the exact all-pair simulation.
-/
noncomputable section
namespace PZK.Padding
open LinearTest.Game Finset
open scoped BigOperators

variable {n : ℕ}

abbrev Slots (n : ℕ) := Fin (2 ^ Nat.clog 2 n)

def index (u : Fin n) : Slots n := u.castLE (Nat.le_pow_clog (by decide) n)

def read (d : Fin n) (q : Slots n) : Fin n :=
  if h : q.val < n then ⟨q.val,h⟩ else d

@[simp] theorem read_index (d u : Fin n) : read d (index u) = u := by
  simp [read,index]

theorem unused (d : Fin n) (q : BitVec (Nat.clog 2 n)) (h : n ≤ q.toNat) :
    read d q.toFin = d :=
  dif_neg (not_lt.mpr h)

theorem round_trip (d u : Fin n) : read d (BitVec.ofFin (index u)).toFin = u :=
  read_index _ _

variable {G : LCS} (r₀ : Fin G.rows) (z : Fin G.vars)

/-- The verifier asks only valid indices. Unused Alice names represent the same
row as `r₀`, and unused Bob names never appear at a port. -/
def padded : LCS where
  tape := G.tape
  rows := 2 ^ Nat.clog 2 G.rows
  vars := 2 ^ Nat.clog 2 G.vars
  draw w := index (G.draw w)
  arity r := G.arity (read r₀ r)
  positive _ := G.positive _
  maxArity := G.maxArity
  width _ := G.width _
  port r i := index (G.port (read r₀ r) i)
  distinct _ := (Fin.castLE_injective _).comp (G.distinct _)
  rhs r := G.rhs (read r₀ r)

theorem widths :
    Nat.clog 2 (padded r₀).rows = Nat.clog 2 G.rows ∧
    Nat.clog 2 (padded r₀).vars = Nat.clog 2 G.vars :=
  ⟨Nat.clog_pow 2 _ (by decide),Nat.clog_pow 2 _ (by decide)⟩

def extend (S : Strategy G) : Strategy (padded r₀) where
  aliceDim := S.aliceDim
  alicePos := S.alicePos
  bobDim := S.bobDim
  bobPos := S.bobPos
  state := S.state
  alice q := S.alice (read r₀ q)
  bob u := S.bob (read z u)

theorem extend_row (S : Strategy G) (q : Slots G.rows) :
    rowWin (extend r₀ z S) q = rowWin S (read r₀ q) := by
  apply expect_congr rfl
  intro i _
  change win S.state (S.alice (read r₀ q)) (S.bob (read z (index (G.port (read r₀ q) i))))
    (accepts (G := G) (read r₀ q) i) = _
  rw [read_index]

theorem extend_score (S : Strategy G) : score (extend r₀ z S) = score S := by
  apply expect_congr rfl
  intro w _
  exact (extend_row r₀ z S (index (G.draw w))).trans (congrArg (rowWin S) (read_index _ _))

/-- Restrict an arbitrary strategy for the enlarged game to the asked indices.
In particular, additional measurements on unused strings cannot raise the value. -/
def restrict (S : Strategy (padded r₀)) : Strategy G where
  aliceDim := S.aliceDim
  alicePos := S.alicePos
  bobDim := S.bobDim
  bobPos := S.bobPos
  state := S.state
  alice r := Eq.mp (congrArg (fun q => POVM (Fin S.aliceDim) (Answer G q))
    (read_index r₀ r)) (S.alice (index r))
  bob v := S.bob (index v)

theorem restrict_row (S : Strategy (padded r₀)) (r : Fin G.rows) :
    rowWin S (index r) = rowWin (restrict r₀ S) r := by
  let F (q : Fin G.rows) (A : POVM (Fin S.aliceDim) (Answer G q)) :=
    𝔼 i, win S.state A (S.bob (index (G.port q i))) (accepts (G := G) q i)
  have ht {s t : Fin G.rows} (e : s = t) (A : POVM (Fin S.aliceDim) (Answer G s)) :
      F s A = F t (Eq.mp (congrArg (fun q => POVM (Fin S.aliceDim) (Answer G q)) e) A) := by
    subst t
    rfl
  exact ht (read_index r₀ r) (S.alice (index r))

theorem restrict_score (S : Strategy (padded r₀)) : score S = score (restrict r₀ S) :=
  expect_congr rfl (fun w _ => restrict_row r₀ S (G.draw w))

theorem ranges :
    Set.range (score (G := padded r₀)) = Set.range (score (G := G)) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨S,rfl⟩
    exact ⟨restrict r₀ S,(restrict_score r₀ S).symm⟩
  · rintro _ ⟨S,rfl⟩
    let z := G.port r₀ ⟨0,G.positive _⟩
    exact ⟨extend r₀ z S,extend_score r₀ z S⟩

theorem value_unchanged : value (padded r₀) = value G := congrArg sSup (ranges r₀)

def simulate {I : Type} (sim : ∀ r : Fin G.rows, Fin G.vars → I → Answer G r × Bool)
    (q : Slots G.rows) (v : Slots G.vars) : I → Answer (padded r₀) q × Bool :=
  sim (read r₀ q) (read z v)

theorem all_strings {I : Type} [Fintype I] {S : Strategy G}
    {sim : ∀ r : Fin G.rows, Fin G.vars → I → Answer G r × Bool}
    (hs : score S = 1) (he : Exact S sim) :
    score (extend r₀ z S) = 1 ∧ Exact (extend r₀ z S) (simulate r₀ z sim) :=
  ⟨(extend_score r₀ z S).trans hs,fun q v a b => he (read r₀ q) (read z v) a b⟩


open Blocks

/-- The designated fallback is the single equation imposing the zero pin. -/
def singleton (A : LCS) (h : ArityFour A) : Fin (game A h).rows := rowCode A none

theorem singleton_data (A : LCS) (h : ArityFour A) :
    (game A h).arity (singleton A h) = 1 ∧ (game A h).rhs (singleton A h) = false ∧
      ∀ i, (game A h).port (singleton A h) i = pin A := by
  exact (transfer A h (fun n p t => n = 1 ∧ t = false ∧ ∀ i, p i = pin A) none).mpr
    ⟨rfl,rfl,fun _ => rfl⟩

/-- Simultaneous perfect simulation, including every unused binary question. -/
theorem all_block_strings (A : LCS) (h : ArityFour A) (hp : attained A) :
    ∃ S : Strategy (padded (singleton A h)), score S = 1 ∧
      Exact S (simulate (singleton A h) (pin A) (rule (game A h) (pin A))) := by
  obtain ⟨T,ht,he⟩ := lemma_10_5 A h hp
  exact ⟨_,all_strings (singleton A h) (pin A) ht he⟩

end PZK.Padding
