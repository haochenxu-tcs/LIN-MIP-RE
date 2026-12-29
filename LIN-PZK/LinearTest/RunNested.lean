import LinearTest.RunCircuit

/-! # Conditional joint failure for the nested arithmetic tests (P C.2)
The active circuit is computed from the four rounded exponents at the
outer root. Named scalar slots are shared by construction. Their auxiliary
base charts may still depend on both outer coordinates, as allowed in P.
-/
namespace LinearTest.Run
open InnerReadout NestedGate Finset
open Valuation (Charts)
open scoped BigOperators

variable {M : ℕ} [NeZero M]

def branch (P R : Register M) (z : Run.Pair M) : List (Registers.Gate Port) :=
  Registers.compile (circuit ((reports P R).sum z) ((reports P R).step z.1))

structure Nested (P R : Register M) where
  d : Raw M
  V : Raw M
  X : Charts M (Raw M)
  table : Run.Pair M → Port → Register M
  Q : ∀ z, Fin (branch P R z).length → Corr M

variable {P R : Register M} (D : Nested P R)

def Nested.raw (z : Run.Pair M) : Port → Raw M
  | .scale => D.d
  | .old .v => D.V
  | .old .x => D.X.x z.1
  | .old .y => D.X.y z.2
  | .old .s => D.X.s (z.1+z.2)
  | .old .w => D.X.x (z.1+1)
  | i => (D.table z i).toRaw

def Nested.reg (z : Run.Pair M) (i : Port) : Register M :=
  { D.table z i with toRaw := D.raw z i }

def nestedTest (z : Run.Pair M) : Root M M → Bool :=
  check .unit (D.reg z) (branch P R z) (D.Q z)

noncomputable section
def Nested.read : Inner M := fun z i => (D.reg z i).read

def Nested.shared : Sharing D.read where
  d := D.d.read
  V := D.V.read
  X := ⟨fun n => (D.X.x n).read,fun n => (D.X.y n).read,fun n => (D.X.s n).read⟩
  scale _ := rfl
  v _ := rfl
  x _ := rfl
  y _ := rfl
  s _ := rfl
  w _ := rfl

set_option maxHeartbeats 800000 in
theorem inner_rates {ξ : ℝ}
    (h : (𝔼 z, rate (nestedTest D z)) ≤ ξ) :
    Arithmetic.InnerRates 1 ξ P.read R.read := by
  refine ⟨reports P R,D.read,fun _ z => rate (nestedTest D z),rounding P R,
    ⟨D.shared⟩,fun _ _ => rate_nn _,fun _ => h,?_⟩
  intro z
  simp only [sum_const,card_univ,Fintype.card_fin,one_smul]
  intro hz
  exact check_tests (ξ := rate (nestedTest D z)) (α := Port) (M := M) .unit (D.reg z) (branch P R z) (D.Q z) le_rfl hz

end
end LinearTest.Run
