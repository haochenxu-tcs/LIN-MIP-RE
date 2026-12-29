import ProgramClock
import OneRound

/-!
# Charges on individual verifier and simulator inputs

One can run the searches on demand. The sampler uses one row search,
one local single-bit test and one port search. Grading reads the local
right-hand side. The simulator reads the local control bits and fills
four port registers before applying its finite output rule. We charge
for all four registers even on a pin. The input-independent factors in
the final estimate absorb repeated searches, so caching is unnecessary.
-/
noncomputable section
namespace PZK.Compiled.Program
open LinearTest Parity Game Input Input.Index Input.Transducer Finset Binary
open scoped Classical BigOperators
local instance : Fintype template.Token := template.finite_token
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 650000
set_option Elab.async false
attribute [local irreducible] Hon.System.time Hon.System.span Hon.Generate.concrete
  Hon.Generate.directionMap

variable (V : Compiled.Program) (x : Word)

def rows : ℕ := 2 ^ (V.base x + 8)

def readRow (j : ℕ) :=
  scan (TapeRecord.names (V.row x) (V.unitCost x)) j (V.rows x)

def readPort (r i : ℕ) :=
  scan (TapeRecord.labels (V.row x) (V.unitCost x)) (4*r+i) (4*V.rows x)

def localTime (r : ℕ) := TapeRecord.runtime (V.row x) (V.unitCost x) r

theorem actual_row (j : ℕ) : (V.readRow x j).1 = TapeRecord.draw (V.row x) j :=
  TapeRecord.run_draw _ _ _

theorem actual_port (r i : ℕ) : (V.readPort x r i).1 = TapeRecord.port (V.row x) r i :=
  TapeRecord.run_port _ _ _ _

private theorem term (f : ℕ → ℕ) {i N : ℕ} (h : i < N) :
    f i ≤ ∑ j ∈ range N, f j :=
  single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr h)

private theorem costs (N : ℕ) (a b f : ℕ → ℕ) :
    let C := ((∑ i ∈ range N, a i) + ∑ i ∈ range (4*N), b i) + ∑ i ∈ range N, f i
    (∀ i, i < N → a i ≤ C) ∧
    (∀ r j, r < N → j < 4 → b (4*r+j) ≤ C) ∧
    (∀ i, i < N → f i ≤ C) := by
  intro C
  refine ⟨fun i hi => ?_,fun r j hr hj => ?_,fun i hi => ?_⟩
  · have := term a hi
    omega
  · have := term b (show 4*r+j < 4*N by omega)
    omega
  · have := term f hi
    omega

theorem costs_le :
    (∀ j, j < V.rows x → (V.readRow x j).2 ≤ V.tableTime x) ∧
    (∀ r i, r < V.rows x → i < 4 → (V.readPort x r i).2 ≤ V.tableTime x) ∧
    (∀ j, j < V.rows x → V.localTime x j ≤ V.tableTime x) := by
  unfold readRow readPort localTime tableTime TapeRecord.total allCharges rows
  exact costs _ _ (fun j => (scan (TapeRecord.labels (V.row x) (V.unitCost x))
    j (4*2^(V.base x+8))).2) _

def verifierTime (t : Bits (V.randomness x)) :=
  let j := (TestResample.index _ (Round.toss (V.base x) t).1).val
  let q := V.sample x t
  V.load x + V.unitCost x + (V.readRow x j).2 + V.localTime x q.sent.1 +
    (V.readPort x q.sent.1 q.i.val).2 + V.localTime x q.sent.1 + V.finishTime x

def simulatorTime (r : ℕ) :=
  V.load x + V.unitCost x + V.localTime x r +
    (∑ i : Fin 4, (V.readPort x r i.val).2) + V.finishTime x

theorem verifier_time (t : Bits (V.randomness x)) :
    V.verifierTime x t ≤ 5 * V.work x := by
  let q := V.sample x t
  have hr : q.sent.1 < V.rows x := by
    exact ((V.oneRound x).alice t).trans_lt ((V.namesAt x).row _).isLt
  have hi : q.i.val < 4 := q.i.isLt.trans_le (by split <;> decide)
  have ha := (V.costs_le x).1 _ (TestResample.index _ (Round.toss (V.base x) t).1).isLt
  have hb := (V.costs_le x).2.1 _ _ hr hi
  have hc := (V.costs_le x).2.2 _ hr
  unfold verifierTime work
  dsimp only
  dsimp only [q] at hb hc
  omega

theorem simulator_time {r : ℕ} (h : r < V.rows x) :
    V.simulatorTime x r ≤ 5 * V.work x := by
  have ha := (V.costs_le x).2.2 _ h
  have hb : (∑ i : Fin 4, (V.readPort x r i.val).2) ≤ 4 * V.tableTime x := by
    simpa only [card_univ,Fintype.card_fin,smul_eq_mul] using
      sum_le_card_nsmul univ (fun i : Fin 4 => (V.readPort x r i.val).2)
        (V.tableTime x) (fun i _ => (V.costs_le x).2.1 _ _ h i.isLt)
  unfold simulatorTime work
  omega

/-- The two bounds share the same polynomial. The grade and simulation
branches have fixed control cost for every legal reply and coin triple.
The simulator bound even covers unused row strings of the advertised size. -/
def EveryTape : Prop :=
  ∃ C D : ℕ, ∀ x : Word,
    (∀ t, V.verifierTime x t ≤ C*(x.length+1)^D) ∧
    (∀ r, r < 2^V.aliceBits x → V.simulatorTime x r ≤ C*(x.length+1)^D)

theorem everyTape : V.EveryTape := by
  obtain ⟨C,D,h⟩ := V.polynomial.scale 5
  exact ⟨C,D,fun y => ⟨fun t => (V.verifier_time y t).trans (h y),
    fun _ hr => (V.simulator_time y hr).trans (h y)⟩⟩

end PZK.Compiled.Program
