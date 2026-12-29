import IndexedSource
import TestMix
import InputBudget
import ConvertBlock

/-!
# The finite table and the two fair selectors

The fixed table is independent of the input and contains one entry for
each fixed tape. Its labels are copied into the joint alphabet. The
other two fields are supplied by the group-product and mask routines.
The comparison charge permits even unary identifiers from the entire
letter alphabet.
-/
noncomputable section
namespace PZK.Input.Index.Parameters
open LinearTest LinearTest.Parity LinearTest.Hon.Generate
  Transducer Dummy Multiply SparseOp Binary
open scoped Classical
local instance : Fintype template.Token := template.finite_token
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 650000
set_option Elab.async false
attribute [local irreducible] Hon.System.time Hon.System.span concrete directionMap

variable (P : Parameters) (u : Instance)

abbrev Letter := IndexedTape.Letter Key (Group u) P.alphabet

def nameCharge := Fintype.card (Draw.Ground 8) + 168 * Address.count u.m +
  (Fintype.card (IndexedTape.Key Key) + Fintype.card (BitGame.Three × P.alphabet)) + 1

theorem nameCharge_eq : P.nameCharge u = Fintype.card (P.Letter u) :=
  (Budget.letters u P.alphabet).symm

def charge := TestRun.width (Index.width*101) (IndexedTape.Plan.length P.p (Dummy.size P.system))
  (P.nameCharge u)

theorem test_size (z : Bits (P.fixed.suite.t u)) :
    TestRun.size (P.nameCharge u) (TestRun.encode (P.fixed.tests u z)) ≤ P.charge u :=
  TestRun.size_le _ _ (P.fixed.suite.bounded u z)

theorem name_bounded (c : Nat.Partrec.Code) :
    Bounded (fun x => P.nameCharge (instanceOfCode c x)) :=
  (Budget.alphabet_bound c P.alphabet).below (fun _ => (P.nameCharge_eq _).le)

theorem charge_bounded (c : Nat.Partrec.Code) :
    Bounded (fun x => P.charge (instanceOfCode c x)) :=
  TestRun.width_bounded _ _ (P.name_bounded c)

def staticTable := TestResample.table (fixedTape P.system)

theorem static_length : P.staticTable.length = 2 ^ fixedTime P.system :=
  List.length_ofFn

def static (z : Bits (fixedTime P.system)) : Test (P.Letter u) × ℕ :=
  TestRun.fixed (incl u) (P.charge u) P.staticTable z

theorem static_eq (z : Bits (fixedTime P.system)) :
    (P.static u z).1 = tests P.system u z :=
  TestRun.fixed_eq (incl u) (P.charge u) (fixedTape P.system) z

abbrev DeckRoutine := Bits (Deck.extra Generator ListKey + depth u) → Test (P.Letter u) × ℕ
abbrev MaskRoutine := Bits (random u + Index.width*101) → Test (P.Letter u) × ℕ

def assemble (d : P.DeckRoutine u) (m : P.MaskRoutine u) (z : Bits (P.fixed.suite.t u)) :=
  TestRun.mix (P.static u) (TestRun.mix d m) z

theorem assemble_eq (d : P.DeckRoutine u) (m : P.MaskRoutine u)
    (hd : ∀ z, (d z).1 = deck (H:=H 8 P.p J) u z)
    (hm : ∀ z, (m z).1 = masks u P.alphabet P.p z)
    (z : Bits (P.fixed.suite.t u)) :
    (P.assemble u d m z).1 = P.fixed.tests u z :=
  TestRun.mix_eq (P.static u) (TestRun.mix d m) (P.static_eq u)
    (TestRun.mix_eq d m hd hm) z

def assemblyCost (c₁ c₂ : ℕ) :=
  TestRun.fixedBudget (fixedTime P.system) (P.charge u) +
    (c₁ + c₂ + (2 ^ (P.fixed.suite.t u) + 1)) + (2 ^ (P.fixed.suite.t u) + 1)

theorem assemble_le (d : P.DeckRoutine u) (m : P.MaskRoutine u) {c₁ c₂ : ℕ}
    (hd : ∀ z, (d z).2 ≤ c₁) (hm : ∀ z, (m z).2 ≤ c₂) (z : Bits (P.fixed.suite.t u)) :
    (P.assemble u d m z).2 ≤ P.assemblyCost u c₁ c₂ := by
  have ht : P.fixed.suite.t u < 2 ^ (P.fixed.suite.t u) := Nat.lt_two_pow_self
  let a := fixedTime P.system
  let b := Deck.extra Generator ListKey + depth u
  let g := random u + Index.width*101
  have ht' : P.fixed.suite.t u = a + (b+g+1) + 1 := rfl
  refine (TestRun.mix_le (P.static u) (TestRun.mix d m)
    (TestRun.fixed_le _ _ _) (TestRun.mix_le d m hd hm) z).trans ?_
  change TestRun.fixedBudget a _ + (c₁ + c₂ + (b+g+2)) + (a+(b+g+1)+2) ≤ _
  unfold assemblyCost
  exact Nat.add_le_add (Nat.add_le_add le_rfl (Nat.add_le_add le_rfl (by omega))) (by omega)

theorem assembly_bounded (c : Nat.Partrec.Code) {C D : PZK.Word → ℕ}
    (hC : Bounded C) (hD : Bounded D) :
    Bounded (fun x => P.assemblyCost (instanceOfCode c x) (C x) (D x)) := by
  have h := P.charge_bounded c
  have ht := (Budget.tape_bound P.fixed c).add (Bounded.scalar 1)
  have hs := ((Bounded.scalar ((fixedTime P.system+1)*(2^(fixedTime P.system)+4))).add
    ((h.add (Bounded.scalar 3)).scale (2^(fixedTime P.system)))).add h
  exact (hs.add ((hC.add hD).add ht)).add ht

end PZK.Input.Index.Parameters
