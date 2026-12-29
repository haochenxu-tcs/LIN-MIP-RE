import LinearTest.TableRead
import LinearTest.TablePlan

/-! # A single arithmetic plan for every power of two and every offset -/
noncomputable section
namespace LinearTest.Table8
open ChartsRecovery Chart Finset
open scoped Classical BigOperators
open Arithmetic

variable {k M L m : ℕ} (H : PolyGate.Poly k)

abbrev arity := wireCount (Token H) Move
def plan (hm : 0 < m) (E : Draw.Residue m) : Draw.Plan 8 (arity H) Style :=
  program (view H) move hm E (decideAt H E)

theorem steps (hm : 0 < m) (E : Draw.Residue m) :
    (plan H hm E).Fixed (univ.image move) :=
  program_fixed _ _ _ _ _

variable [NeZero L] [NeZero M] (g : Book H L M) (E : ZMod L)
    (p : Run.Pair L) (z : Fin 8 → ZMod M)

theorem main_eq :
    testAt .unit (Circuit H) (wire H (visible H g E p z)) (cover H (visible H g E p z)) =
      Run.outer (tables H g) (root z) := by
  have hw := funext (wire_eq H g E p z)
  have hc := funext (cover_eq H g E p z)
  rw [hw,hc]
  have hx := check_observe (α := Reg H) .unit (register H g) (Circuit H) (correction H g) z
  refine hx.trans ?_
  rfl

theorem external_eq :
    extCheck (front H (visible H g E p z) (.inr false))
      (front H (visible H g E p z) (.inr true) none)
      (wire H (visible H g E p z) .scale)
      (wire H (visible H g E p z) (.old (PolyGate.code H))) E p =
      Run.outside (tables H g) E.val 0 (p,(z 2,z 3)) := by
  rw [wire_eq,wire_eq,front_eq,funext (front_eq H g E p z (.inr false))]
  exact ext_eq (main H g (.inr false)) (main H g (.inr true) 0)
    (register H g .scale) (register H g (.old (PolyGate.code H))) E p z

theorem inside_eq (i : PolyGate.Wire H) :
    innerCheck (wire H (visible H g E p z) (.old i)) (wire H (visible H g E p z) .scale)
      (back H (visible H g E p z) i) =
      Run.inside (tables H g) i (z 0,z 1) (root (last z)) := by
  rw [wire_eq,wire_eq,back_eq]
  exact inner_eq (register H g (.old i)) (register H g .scale) (row H g i) z

theorem visible_eq :
    decideAt H E p (visible H g E p z) =
      Run.acceptAt (tables H g) E.val 0 (combined L M (p,z)) := by
  unfold decideAt
  simp only [main_eq,inside_eq,external_eq]
  rfl

theorem table_law :
    Run.rate (fun x : Run.Pair L × (Fin 8 → ZMod M) =>
      decideAt H E x.1 (visible H g E x.1 x.2)) =
      Run.rate (Run.acceptAt (tables H g) E.val 0) := by
  simp_rw [visible_eq]
  exact reindex _

end LinearTest.Table8
