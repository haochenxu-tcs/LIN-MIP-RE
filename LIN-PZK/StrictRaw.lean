import PTView
import StrictMix
import StrictDeck
import StrictConvert

/-! Complete raw sampler and native access for the actual input code. -/
noncomputable section
namespace Strict
open Fast (Env Small SameArg inp view view_incl view_ext view_alphabet)
open LinearTest LinearTest.Parity PZK PZK.Input PZK.Input.Index Multiply SparseOp
attribute [local instance] LinearTest.Time.Encode.finite_box
open scoped Classical
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
set_option Elab.async false
local instance rawToken : Fintype template.Token := template.finite_token

namespace PT
variable (e : Env) (c : Nat.Partrec.Code)

theorem whole {H : Type} [Fintype H] (A : Hon.System 8 0 Dummy.J H) (p n L : ℕ)
    {j k : e.X → ℕ} (hj : PT e j) (hk : PT e k) :
    PT e (fun x => Time.Runtime.pack n L (Time.Encode.translate (view (inp e c x) (k x))
      (Dummy.whole A p (inp e c x) (TapeRecord.coins _ (j x))))) := by
  let w := inp e c
  let F := fun (x : e.X) (t : Test (IndexedTape.Letter Key
      (PZK.Input.Index.Group (w x)) (Hon.Aux 8 Dummy.J H))) =>
    Time.Runtime.pack n L (Time.Encode.translate (view (w x) (k x)) t)
  have hm := ((deckLen e c).add (maskLen e c)).add (.const 1)
  have sm := ((deckSmall e c).add (maskSmall e c)).add (.const 1)
  have h := ((PT.const (Dummy.fixedTime A)).add hm).add (.const 1)
  have s := ((Small.const (Dummy.fixedTime A)).add sm).add (.const 1)
  refine PT.mix e F (fun x => Dummy.tests A (w x)) (fun x =>
    Draw.mix (Dummy.deck (H := H) (w x)) (masks (w x) (Hon.Aux 8 Dummy.J H) p))
      (.const _) (.const _) hm sm ?_ ?_ (fun x => TapeRecord.coins _ (j x))
      (coinList e h s hj)
  · intro z hz
    exact firstBranch e w k n L (H := Hon.Aux 8 Dummy.J H) (Dummy.fixedTape A) (z := z) hz
  · intro z hz
    refine PT.mix e F (fun x => Dummy.deck (H := H) (w x))
      (fun x => masks (w x) (Hon.Aux 8 Dummy.J H) p)
      (deckLen e c) (deckSmall e c) (maskLen e c) (maskSmall e c) ?_ ?_ z hz
    · exact fun y hy => DeckPT.deck e c H n L (z := y) hk hy
    · exact fun y hy => mask e c (Hon.Aux 8 Dummy.J H) p n L (z := y) hk hy
end PT

attribute [local irreducible] Hon.System.time Hon.System.span Hon.Generate.concrete
  Hon.Generate.directionMap

/-- The input code and all static tables are fixed by the program.
There are no oracle hypotheses at this point. -/
theorem nativeAccess (V : Compiled.Program) : Native V := by
  refine ⟨fun e => PT.tape e V.code V.params.fixed,
    fun e => PT.tapeCount e V.code V.params.fixed, ?_⟩
  intro e j k hj hk
  exact PT.whole e V.code V.params.system V.params.p (width*101)
    (IndexedTape.Plan.length V.params.p (Dummy.size V.params.system)) hj hk

end Strict
