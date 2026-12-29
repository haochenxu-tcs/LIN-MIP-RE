import Advance.ControlPath
import Recovery.FrWords

/-! # Fixed paths in the inverse-word read convention of the frames -/
noncomputable section
namespace LinearTest.Path
open Filter Equiv Expand Test Atom ChartsRecovery
open Words (word)
open scoped Classical Topology

variable {Γ I D K Ω Q : Type} [Fintype I] [Fintype Ω] {a : I → Γ} {h : ℝ}
    (s : Stage a h Ω) (U : D → Perm Ω) (δ : ℝ) (ι : K → D) (Y : K → Perm Q)
    (c : Q → s.Cell)

def Trace : W K → Q → Prop
  | [], _ => True
  | z::w, x => s.Pair (orient U (ι z.1,z.2)) δ (c ((orient Y z)⁻¹ x)) (c x) ∧
    Trace w ((orient Y z)⁻¹ x)

variable {s U δ ι Y c}

theorem Trace.chain {w : W K} {x : Q} (ht : Trace s U δ ι Y c w x) :
    s.Chain U δ (rename ι w) (c (read Y w x)) (c x) := by
  induction w generalizing x with
  | nil => exact Stage.chain_nil.mpr rfl
  | cons z w ih =>
    rw [show rename ι (z::w) = (ι z.1,z.2)::rename ι w from rfl,Stage.chain_cons,
      ChartsRecovery.read,word,mul_inv_rev,Perm.mul_apply]
    exact ⟨_,ih ht.2,ht.1⟩

end LinearTest.Path
