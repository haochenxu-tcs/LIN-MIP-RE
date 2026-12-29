import OriginChecks
import InputBlock

/-!
# A single interpretation on the indexed alphabet

Extend the structural realization along the inclusion into the joint
alphabet. Every external label, including each fixed anchor, now acts
on the entire external group coordinate.
-/

noncomputable section
namespace PZK.Input.Index.Dummy
open LinearTest LinearTest.Parity LinearTest.ChartsRecovery LinearTest.Table8
  LinearTest.Test LinearTest.BitGame LinearTest.Hon.Origin
open scoped Classical
local instance : Fintype template.Token := template.finite_token
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 350000
set_option Elab.async false
set_option linter.unusedSectionVars false

variable {M p : ℕ} [Fact p.Prime] {H : Type} [Fintype H] (w : Instance)
  (f : Tape.Tables layout (plan w).target M)
  (T : Three → H → Entry p (Draw.action 8 (Address.level w.m+1) M) J)

theorem invariant : Invariant ((plan w).paint f) shapes := by
  intro j g x
  let s := shapes j
  let d := Words.word (Atom.orient (Draw.ground 8)) (Draw.guardWord s g)
  have hd : d ∈ Chart.stabilizer 3 s.v := by
    have hi : d⁻¹ ∈ Chart.stabilizer 3 s.v := by
      rw [show d⁻¹ = _ from Draw.eval_guard s g]
      exact (Draw.fixedGenerators s g).property
    exact inv_mem_iff.mp hi
  rw [map_inv]
  change Chart.color s.v (f (j,x.2 * 1)) (Chart.act x.1 d) =
    Chart.color s.v (f (j,x.2)) x.1
  rw [mul_one,Chart.invariant s.v _ _ hd]

def assignment : (plan w).Tagged (Hon.Aux 8 J H) p M where
  book := f
  aux a := model ((plan w).paint f) T (some (.inr (.inr a)))

theorem agree (a : Hon.Native 8 J H) : (assignment w f T).assign (incl w a) =
    model ((plan w).paint f) T a := by
  rcases a with _|g|j|a <;> rfl

theorem anchored (a : Multiply.Generator) :
    (assignment w f T).assign (incl w (Hon.extName a)) =
      (assignment w f T).externalRep (Multiply.gen w a) := rfl

theorem passed (A : Hon.System 8 0 J H)
    (h : Valid ((plan w).paint f) T A) (x : Choice A) :
    (assignment w f T).accepts (Hon.send (incl w) (fixedCase A x)) := by
  apply Hon.send_honest _ _ _ _ _ (agree w f T)
  cases x with
  | inl x =>
    have hx := source_valid ((plan w).paint f) T A h x
    rcases x with j|y|u <;> exact hx
  | inr g => exact guard_pass ((plan w).paint f) T g

theorem all_pass (A : Hon.System 8 0 J H)
    (h : Valid ((plan w).paint f) T A) (z : Bits (fixedTime A)) :
    (assignment w f T).accepts (tests A w z) := passed w f T A h _

end PZK.Input.Index.Dummy
