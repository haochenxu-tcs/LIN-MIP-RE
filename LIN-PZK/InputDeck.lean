import IndexedDeck
import GroupEnumerate
import ExplicitMarginal
import WordBridge
import LinearTest.DrawGenerators

/-!
# The multiplication tests of the indexed arithmetic game

Each port of each branch is assigned an ordered list of addresses whose
uniform law is exactly its original marginal. Repetitions are kept. The
greedy matching is performed separately for each such list.
-/

noncomputable section
namespace PZK.Input.Index.Multiply
open LinearTest LinearTest.Parity LinearTest.ChartsRecovery LinearTest.Table8
  SparseOp Finset
open scoped Classical BigOperators
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 8192
set_option Elab.async false
local instance : Fintype template.Token := template.finite_token

abbrev ListKey := Σ i : Kind16, Fin (arity i)
abbrev Generator := ↥(Set.range Draw.choose)

variable (w : Instance)

def depth := 8 * Address.level w.m

def gen (b : Generator) : Group w := Draw.reduction (Address.level w.m + 1) b

def key (j : ListKey) := (explicitName w j.1 j.2 0).1

def addresses (j : ListKey) (t : Fin (Address.count w.m)) : Group w :=
  (explicitName w j.1 j.2 (Fin.cast w.count_eq t)).2

theorem marginal (i : Kind16) (a : Fin (arity i)) (f : Name w → ℝ) :
    (𝔼 x, f (sampledName w i a x)) =
      𝔼 t, f (key w ⟨i,a⟩, addresses w ⟨i,a⟩ t) := by
  rw [explicit_marginal w i a f]
  symm
  exact Fintype.expect_equiv (finCongr w.count_eq) _ _ (fun t => rfl)

def enum : List (Group w) := AddressGroup.elements (Address.level w.m+1)

theorem all (g : Group w) : g ∈ enum w :=
  AddressGroup.complete _ g

theorem enum_length : (enum w).length = 168 * Address.count w.m :=
  (AddressGroup.length _).trans (AddressGroup.card_E w.m)

def factors (j : ListKey) : Fin (Address.count w.m) → Group w :=
  SparseMatch.factor (enum w) (addresses w j)

theorem matched (j : ListKey) : Function.Injective (factors w j) ∧
    Function.Injective (fun i => addresses w j i * factors w j i) :=
  SparseMatch.matched (enum w) (addresses w j) (all w) (AddressGroup.card_E _)

def slots : Deck.Slot (Group w) Generator ListKey (depth w) ↪
    Bits (Deck.extra Generator ListKey + depth w) :=
  AddressGroup.placeSlots Generator ListKey _ _ (AddressGroup.card_E w.m)

end PZK.Input.Index.Multiply
