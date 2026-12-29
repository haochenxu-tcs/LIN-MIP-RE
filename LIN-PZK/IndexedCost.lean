import IndexedPrice
import MaskRuntime
import DeckRun

/-!
# The two passes of the indexed test sampler

Every original tape is evaluated using the same finite structural table,
the sparse multiplication routine and the arithmetic mask routine. The
first pass computes the exact random budget. The second pass returns
the compact test on the specified bits, including padding by the test
on the zero source tape. The time bound pays for both enumerations.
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

def src : P.SourceRoutine u :=
  P.assemble u (Budget.deckRun u P.alphabet (P.fixed.name u)) (MaskRuntime.run u P.alphabet P.p)

theorem src_eq (z : Bits (P.fixed.suite.t u)) :
    (P.src u z).1 = P.fixed.tests u z :=
  P.assemble_eq u _ _ (Budget.deckRun_eq u P.alphabet (P.fixed.name u))
    (MaskRuntime.run_eq u P.alphabet P.p) z

theorem src_whole (z : Bits (P.fixed.suite.t u)) :
    (P.src u z).1 = Dummy.whole P.system P.p u z := P.src_eq u z

def prepass := P.count u (P.src u)

def choose (z : Bits (P.fixed.compressed u)) := P.pick u (P.src u) z

theorem prepass_eq : (P.prepass u).1 = P.fixed.compressed u :=
  P.count_eq u _ (P.src_eq u)

theorem choose_eq (z : Bits (P.fixed.compressed u)) :
    (P.choose u z).1 = TestResample.compact (P.fixed.tests u) z :=
  P.pick_eq u _ (P.src_eq u) z

theorem choose_size (z : Bits (P.fixed.compressed u)) :
    TestRun.size (P.nameCharge u) (TestRun.encode (P.choose u z).1) ≤ P.charge u :=
  P.charged u _ (P.src_eq u) z

theorem src_bounded (c : Nat.Partrec.Code) :
    ∃ q : Instance → ℕ, Bounded (fun x => q (instanceOfCode c x)) ∧
      ∀ w z, (P.src w z).2 ≤ q w := by
  obtain ⟨a,d,h⟩ := Budget.deckRun_le
  obtain ⟨b,e,g⟩ := MaskRuntime.run_le
  let q := fun w : Instance => P.assemblyCost w (a*(w.m+1)^d) (b*(w.m+1)^e)
  refine ⟨q,P.assembly_bounded c (((Budget.size_bound c).pow d).scale a)
    (((Budget.size_bound c).pow e).scale b),?_⟩
  exact fun w z => P.assemble_le w _ _ (h w P.alphabet (P.fixed.name w)) (g w P.alphabet P.p) z

theorem both_bounded (c : Nat.Partrec.Code) :
    ∃ a d : ℕ, ∀ x z, (P.prepass (instanceOfCode c x)).2 +
        (P.choose (instanceOfCode c x) z).2 ≤ a * (x.length+1)^d := by
  obtain ⟨q,hb,h⟩ := P.src_bounded c
  exact P.cost_bound c P.src P.src_eq q h hb

end PZK.Input.Index.Parameters
