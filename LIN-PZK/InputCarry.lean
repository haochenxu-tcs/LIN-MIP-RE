import CarryTape
import AddressDigitsSupport
import Mathlib.Tactic.FinCases

/-!
## The indexed addition and increment tests of the input experiment

The context `Ω` may be a digit or a full position in the word. The first
summand is an independent uniform digit. Every occurrence of a digit, the
unit or the radix uses the shared table at the same cyclic argument.
-/
noncomputable section
namespace PZK.Input.CarryQueries
open LinearTest LinearTest.ChartsRecovery LinearTest.Chart LinearTest.Table8 Finset
open PZK.Tuple.Template (Section)
open PZK.AddressDigits (Position HasList)
open scoped BigOperators Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

variable {J Ω : Type} {L M : ℕ} [NeZero L] [Fintype Ω]
    (ty : J → Style) (digit : ZMod L → J) (U B : J) (c : Ω → ZMod L)

def addOp (p : Ω × ZMod L) : Fin 4 → J :=
  ![digit p.2,digit (c p.1),digit (p.2 + c p.1),B]

def incOp (a : ZMod L) : Fin 4 → J :=
  ![digit a,U,digit (a+1),B]

def add := Carry.queries ty (addOp digit B c) (fun p => Carry.carry p.2 (c p.1))

def inc := Carry.queries ty (incOp digit U B) (fun a => (a.val+1)/L)

theorem add_limited : Limited (add ty digit B c) 4 (univ.image move) :=
  Carry.queries_limited ty (addOp digit B c) (fun p => Carry.carry p.2 (c p.1))

theorem inc_limited : Limited (inc ty digit U B) 4 (univ.image move) :=
  Carry.queries_limited ty (incOp digit U B) (fun a => (a.val+1)/L)

variable (hd : ∀ a, ty (digit a) = Carry.probeStyle)
    (hu : ty U = Carry.probeStyle) (hb : ty B = Carry.probeStyle)
    [NeZero M] (f : ∀ j, Section M (ty j))

theorem add_law :
    joint layout (add ty digit B c) M f =
      Run.rate (Carry.addTest (fun a => Carry.probe ty f (digit a) (hd a))
        (Carry.probe ty f B hb) c) := by
  have hs (p : Ω × ZMod L) (i : Fin 4) :
      ty (addOp digit B c p i) = Carry.probeStyle := by
    fin_cases i
    · exact hd _
    · exact hd _
    · exact hd _
    · exact hb
  have h := Carry.query_law (M := M) ty (addOp digit B c) (fun p => Carry.carry p.2 (c p.1)) hs f
  refine h.trans ?_
  unfold Run.rate
  exact Fintype.expect_equiv (Equiv.prodAssoc Ω (ZMod L) (ZMod M)) _ _ (fun _ => rfl)

theorem inc_law :
    joint layout (inc ty digit U B) M f =
      Run.rate (Carry.incTest (fun a => Carry.probe ty f (digit a) (hd a))
        (Carry.probe ty f U hu) (Carry.probe ty f B hb)) := by
  have hs (a : ZMod L) (i : Fin 4) :
      ty (incOp digit U B a i) = Carry.probeStyle := by
    fin_cases i
    · exact hd _
    · exact hu
    · exact hd _
    · exact hb
  have h := Carry.query_law (M := M) ty (incOp digit U B) (fun a => (a.val+1)/L) hs f
  refine h.trans ?_
  rfl

/-- A property of the second operand alone. The entries of the list
may repeat, and the list works simultaneously for all functions. -/
def Listed {T : Type} [Fintype T] (q : T → ZMod L) : Prop :=
  ∃ v : Position L → ZMod L, ∀ g : ZMod L → ℝ, (𝔼 x, g (q x)) = 𝔼 j, g (v j)

theorem listed_uniform : Listed (id : ZMod L → ZMod L) :=
  ⟨fun j => AddressDigits.digit j 0,fun g => (AddressDigits.uniform 0 g).symm⟩

omit [NeZero L] in
theorem listed_symbol (s : Position L → ZMod L) : Listed s := ⟨s,fun _ => rfl⟩

theorem add_marginal [Nonempty Ω] (hc : Listed c) (index : J → Position L) (i : Fin 4) :
    HasList (fun p : Ω × ZMod L => index ((add ty digit B c).name p i)) := by
  obtain ⟨v,hv⟩ := hc
  let z := fun j : Position L => index (digit (AddressDigits.digit j 0))
  fin_cases i
  · refine ⟨z,fun g => ?_⟩
    change (𝔼 p : Ω × ZMod L, g (index (digit p.2))) = _
    simp only [Run.mean_pair,Fintype.expect_const]
    exact (AddressDigits.uniform 0 (fun a => g (index (digit a)))).symm
  · refine ⟨fun j => index (digit (v j)),fun g => ?_⟩
    change (𝔼 p : Ω × ZMod L, g (index (digit (c p.1)))) = _
    rw [Run.mean_pair]
    simp only [Fintype.expect_const]
    exact hv (fun a => g (index (digit a)))
  · refine ⟨z,fun g => ?_⟩
    change (𝔼 p : Ω × ZMod L, g (index (digit (p.2 + c p.1)))) = _
    rw [Run.mean_pair]
    have he (x : Ω) : (𝔼 a, g (index (digit (a+c x)))) = 𝔼 a, g (index (digit a)) :=
      AddressDigits.translated (c x) (fun a => g (index (digit a)))
    simp only [he,Fintype.expect_const]
    exact (AddressDigits.uniform 0 (fun a => g (index (digit a)))).symm
  · refine ⟨fun _ => index B,fun g => ?_⟩
    change (𝔼 _p : Ω × ZMod L, g (index B)) = _
    rw [Fintype.expect_const,Fintype.expect_const]

theorem inc_marginal (index : J → Position L) (i : Fin 4) :
    HasList (fun a : ZMod L => index ((inc ty digit U B).name a i)) :=
  AddressDigits.increment_marginal _

end PZK.Input.CarryQueries
