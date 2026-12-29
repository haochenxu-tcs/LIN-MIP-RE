import TupleTables
import CarryWire
import CarryHonest

/-!
# Tuple certificates and the carry comparisons use the same scalar tables

The rational readout is a function of the first probe alone, even when
different local circuits provide different auxiliary lift charts or bins.
-/

noncomputable section
namespace PZK.Tuple.Template
open LinearTest

variable {n : ℕ} {P : (Fin n → ℕ) → Prop} (A : Template P)
variable {M : ℕ} [NeZero M] {ξ : ℝ}

theorem decode_read {T : A.Reg → GateFit.Wire M} (h : A.Joint ξ T) :
    (Carry.read ξ (T .scale).W.f : ℝ) ≠ 0 ∧
      ∃ x, P x ∧ ∀ k, (Carry.read ξ (T (.old (A.input k))).W.f : ℝ) =
        (Carry.read ξ (T .scale).W.f : ℝ) * (x k : ℝ) := by
  obtain ⟨hd,x,hx,hv⟩ := A.decode h
  have hf (j : A.Reg) := Carry.wire_read (h.gates.wire j) h.gates.hsmall
  rw [hf]
  refine ⟨mul_ne_zero (by norm_num) hd,x,hx,fun k => ?_⟩
  rw [hf,hv,mul_assoc]

theorem fit_read {T : A.Reg → GateFit.Wire M} (h : A.Joint ξ T) (j : A.Reg) :
    Carry.Fit ξ (T j).W.f (Carry.read ξ (T j).W.f : ℝ) :=
  Carry.wire_read_fit (h.gates.wire j) h.gates.hsmall

variable {I : Type} {d : ℝ} {x : I → Fin n → ℕ} {T : I → A.Reg → GateFit.Wire M}

theorem honest_scale (h : A.Honest d x T) (i : I) :
    (T i .scale).W.f = Carry.honest M (1024*d) := by
  rw [h.scale,Carry.honest,mul_div_cancel_left₀ _ (by norm_num : (1024:ℝ) ≠ 0)]
  rfl

theorem honest_input (h : A.Honest d x T) (i : I) (k : Fin n) :
    (T i (.old (A.input k))).W.f = Carry.honest M (1024*d*x i k) := by
  rw [h.input,Carry.honest,mul_assoc,mul_div_cancel_left₀ _ (by norm_num : (1024:ℝ) ≠ 0)]
  rfl

end PZK.Tuple.Template
