import DummyFamily
import IndexedGeometry

/-!
# Reading the indexed alphabet from a structural plan
-/
noncomputable section
namespace PZK.Input.Index.Dummy
open LinearTest ChartsRecovery Table8
open scoped Classical
local instance : Fintype template.Token := template.finite_token
set_option synthInstance.maxSize 8192

variable {H : Type} [Fintype H] {p : ℕ}

abbrev structural (w : Instance) (A : Hon.System 8 0 J H) :=
  Draw.padded A.time (Hon.Aux 8 J H) (empty w)

def pts (w : Instance) (A : Hon.System 8 0 J H)
    (S : (structural w A).Points p) : (plan w).Points (Hon.Aux 8 J H) p where
  A := S.A
  finite := S.finite
  dec := S.dec
  dim := S.dim
  f := S.f
  point := S.read ∘ read w
  mask := fun _ => true

end PZK.Input.Index.Dummy
