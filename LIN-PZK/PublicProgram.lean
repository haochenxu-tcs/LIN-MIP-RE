import IndexedConvert
import TapeRecordsPublic

/-!
# A finite program for both the verifier and the simulator

The only variable input to the program is a binary word. The code,
relation tables and finite field are fixed. Public names are obtained
by searching the tapes that give the same local row or port names.
The proof matching the physical names to the abstract game is separate
from all three operations.
-/
noncomputable section
namespace PZK.Compiled
open LinearTest Parity Game Input Input.Index Input.Transducer Nat.Partrec
  Finset Simulation
open scoped Classical BigOperators
local instance : Fintype template.Token := template.finite_token
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 650000
set_option Elab.async false
attribute [local irreducible] Hon.System.time Hon.System.span Hon.Generate.concrete

structure Program where
  params : Parameters
  code : Code

namespace Program
variable (V : Program)

abbrev input := instanceOfCode V.code
abbrev source := V.params.typed V.code
def game : Family := V.source.output
def base := V.params.tape V.code
def aliceBits (x : Word) := V.base x + 8
def bobBits (x : Word) := V.base x + 10
def randomness (x : Word) := V.base x + 10
def questions (x : Word) := max (V.aliceBits x) (V.bobBits x)
def row (x : Word) (t : Bits (V.base x)) :=
  (V.params.record (V.input x) t).1

theorem row_eq (x : Word) : V.row x = V.params.emitted V.code x :=
  funext (V.params.record_emitted V.code x)

def ask (x : Word) (t : Bits (V.aliceBits x)) (a : Fin 4) : ℕ × ℕ :=
  TapeRecord.ask (V.row x) (Flat.bitsEquiv _ t).val a

def grade (x : Word) (r i : ℕ) (a : List Bool) (b : Bool) : Bool :=
  TapeRecord.grade (V.row x) r i a b

def simulate (x : Word) (r u : ℕ) (z : Coins) : List Bool × Bool :=
  TapeRecord.simulate (V.row x) r u z

/-- This is a proof that the output identifiers implement the abstract
row and variable alphabets. It is not an argument of the program. -/
abbrev Names (x : Word) := TapeRecord.Public (V.row x) (V.game x) (V.source.pad x)

theorem names (x : Word) : Nonempty (V.Names x) := by
  unfold Names
  rw [V.row_eq]
  exact (V.params.tables V.code x).public

def namesAt (x : Word) : V.Names x := Classical.choice (V.names x)

theorem input_linear : LinearInput V.input := linear_code V.code

theorem lengths : ∃ D : ℝ, ∀ x : Word, 2 ≤ x.length →
    (max (V.questions x) (V.randomness x) : ℕ) ≤ sharp x.length + D := by
  obtain ⟨D,h⟩ := V.params.public_bound V.code
  refine ⟨D,fun x hx => le_trans (Nat.cast_le.mpr ?_) (h x hx)⟩
  change max (max (V.base x+8) (V.base x+10)) (V.base x+10) ≤ V.base x+10
  omega

theorem log_questions : ∃ K : ℝ, 0 < K ∧ ∀ x : Word, 2 ≤ x.length →
    (V.questions x : ℝ) ≤ K * bits (x.length + 2) := by
  obtain ⟨D,hD⟩ := V.lengths
  refine ⟨1 + |D|,by positivity,fun x hx => ?_⟩
  have hn : 1 ≤ bits (x.length+2) := bits_one (by omega)
  have hl := Real.logb_nonneg (show (1:ℝ) < 2 by norm_num) (bits_one hx)
  have hb : bits x.length ≤ bits (x.length+2) :=
    Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast (by omega : 0 < x.length))
      (by exact_mod_cast (by omega : x.length ≤ x.length+2))
  refine (Nat.cast_le.mpr (le_max_left _ _)).trans ((hD x hx).trans ?_)
  rw [add_mul,one_mul]
  exact add_le_add ((sub_le_self _ hl).trans hb)
    ((le_abs_self D).trans (le_mul_of_one_le_right (abs_nonneg D) hn))

/-- The physical identifiers are injective on the two marginal supports.
The tape law includes both the row and the uniformly selected position.
The test of the returned answers agrees for every possible answer. -/
structure Interface : Prop where
  alice : ∀ x, Function.Injective (V.namesAt x).row
  bob : ∀ x, Function.Injective (V.namesAt x).col
  fits : ∀ x (r : Fin (V.game x).rows) (u : Fin (V.game x).vars),
    ((V.namesAt x).row r).val < 2^V.aliceBits x ∧
    ((V.namesAt x).col u).val < 2^V.bobBits x
  coins : ∀ x, V.randomness x = (V.game x).tape + 2
  ask : ∀ x (f : ℕ × ℕ → ℝ),
    (𝔼 t, 𝔼 a, f (V.ask x t a)) =
      𝔼 y, 𝔼 i, f (((V.namesAt x).row ((V.game x).draw y)).val,
        ((V.namesAt x).col ((V.game x).port ((V.game x).draw y) i)).val)
  grade : ∀ x r i (a : Answer (V.game x) r) b,
    V.grade x ((V.namesAt x).row r).val i.val (List.ofFn a) b =
      accepts (G:=V.game x) r i a b

theorem interface : V.Interface :=
  ⟨fun x => (V.namesAt x).row_inj,fun x => (V.namesAt x).col_inj,
   fun x => (V.namesAt x).lengths,fun _ => rfl,fun x => (V.namesAt x).ask_law,
   fun x => (V.namesAt x).grade_correct⟩

/-- One finite-dimensional strategy for each member, exact on the
Cartesian product of Alice's and Bob's questions. -/
def Wins (s : ℝ) (L : Language) : Prop :=
  (∀ x, L x → ∃ T : Strategy (V.game x), score T = 1 ∧
    ∀ r u a b, born T.state (T.alice r) (T.bob u) a b =
      𝔼 z : Coins, if V.simulate x ((V.namesAt x).row r).val ((V.namesAt x).col u).val z =
        (List.ofFn a,b) then (1:ℝ) else 0) ∧
  (∀ x, ¬L x → value (V.game x) ≤ s)

theorem upper {s : ℝ} (hs : s < 1) {L : Language} (h : V.Wins s L) : L ∈ RE := by
  apply V.source.upper hs _ h.2
  intro x hx
  obtain ⟨T,ht,_⟩ := h.1 x hx
  exact ⟨T,ht⟩

end Program

theorem all_codes (P : Parameters) :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧ ∀ c : Code, (Program.mk P c).Wins s (acceptsCode c) := by
  obtain ⟨s,hp,hs,h⟩ := P.threshold_all
  refine ⟨s,hp,hs,fun c => ⟨?_,(h c (P.typed c)).2⟩⟩
  intro x hx
  obtain ⟨T,ht,he⟩ := (h c (P.typed c)).1 x hx
  exact ⟨T,ht,((Program.mk P c).namesAt x).exact he⟩

end PZK.Compiled
