import DummyPaint
import OriginConcrete

/-!
# Concrete bounded structural block for the indexed arithmetic tests

All selectors and word lengths are fixed before the instance. The
finite lists of true chart, tag and crossed-product relators are
arbitrary. The structural branch and all arithmetic branches use the
same honest assignment on their shared alphabet.
-/

noncomputable section
namespace PZK.Input.Index.Dummy
open LinearTest LinearTest.Parity LinearTest.ChartsRecovery LinearTest.Table8
  LinearTest.BitGame LinearTest.Hon.Origin
open scoped Classical
local instance : Fintype template.Token := template.finite_token
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 350000
set_option Elab.async false
attribute [local irreducible] Hon.System.time Hon.System.span

def makeBlock {H : Type} [Fintype H] {p : ℕ} [Fact p.Prime] (A : Hon.System 8 0 J H)
    (h : ∀ {m M : ℕ} (b : J → Draw.World 8 m M → Bool), Invariant b shapes →
      ∃ T : Three → H → Entry p (Draw.action 8 m M) J, Valid b T A) :
    Block (Hon.Aux 8 J H) p (size A) (fixedTime A) where
  v := tests A
  name w a := incl w (Hon.extName a)
  bounded := bounded A
  realize := by
    intro w M i f _
    obtain ⟨T,hT⟩ := h ((plan w).paint f) (invariant w f)
    exact ⟨assignment w f T,rfl,anchored w f T,all_pass w f T A hT⟩

variable (p : ℕ) [Fact p.Prime] (R : Hon.Relators 8 J (Hon.Generate.H 8 p J))
  (C : Hon.Lift.Laws (Hon.Generate.directionMap 8 p J))

def block : Block (Hon.Aux 8 J (Hon.Generate.H 8 p J)) p
    (size (Hon.Generate.concrete 0 p shapes R C))
    (fixedTime (Hon.Generate.concrete 0 p shapes R C)) :=
  makeBlock (Hon.Generate.concrete 0 p shapes R C)
    (fun b hb => ⟨_,concrete_valid b shapes hb R C⟩)

theorem perfect (h2 : (2 : ZMod p) ≠ 0) (w : Instance) (hw : Halt w.E) :
    Game.attained ((block p R C).suite.parity p w) :=
  (block p R C).perfect h2 w hw

end PZK.Input.Index.Dummy
