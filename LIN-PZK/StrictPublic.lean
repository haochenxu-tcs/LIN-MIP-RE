import PTView
import StrictLast
import StrictRaw
import PTPublic
noncomputable section
namespace Strict
open Fast (Env Small SameArg inp view view_incl view_ext view_alphabet)
open LinearTest PZK
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 650000
local instance fieldToken : Fintype PZK.Input.template.Token := PZK.Input.template.finite_token

/-- The same hypotheses also certify all seven fields of the ordinary,
    pre-transformation game. The witness here is a first-order program
    derivation, separate from the PolyStack access proposition. -/
theorem sourceFieldsPT (V : Compiled.Program) (h : Ready (Fast.access V))
    (hb : ∀ e : Env, PT e (fun x => V.base (e.word x))) :
    FieldsPT V.source.family := by
  have he : (fun w => LastMile.source (V.params.emitted V.code w)) = Fast.access V := by
    funext w
    rw [Fast.access,V.row_eq]
  rw [← he] at h
  exact FieldsPT.of_models (V.params.tables V.code) h hb

end Strict


namespace Strict.Native
open Fast (Env Small SameArg inp view view_incl view_ext view_alphabet)
open LinearTest PZK
open scoped Classical
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 4096
local instance accessToken : Fintype PZK.Input.template.Token := PZK.Input.template.finite_token
attribute [local irreducible] Hon.System.time Hon.System.span Hon.Generate.concrete
  Hon.Generate.directionMap

variable {V : PZK.Compiled.Program} (h : Native V)
include h

theorem ready : Strict.Ready (Fast.access V) where
  bounded := V.count_bound
  count := fun {e} => sourceN h e
  single := fun {e} {_} hj => sourceSingle h e hj
  rhs := fun {e} {_} hj => sourceRhs h e hj
  sameRow := fun {e} {_ _} hi hj => sourceSameRow h e hi hj
  samePort := fun {e} {_ _} hi hj => sourceSamePort h e hi hj

theorem fields : FieldsPT V.source.family := sourceFieldsPT V (ready h) (base h)

end Strict.Native
