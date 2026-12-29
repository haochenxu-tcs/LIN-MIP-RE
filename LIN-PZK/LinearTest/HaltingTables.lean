import LinearTest.DPRMEquiv
import LinearTest.TraceDioph
import LinearTest.DiophMachine
import LinearTest.ArithmeticSequence

/-! # From any RE language to one arithmetic table template, and back

One polynomial works for all machines and endpoints. The special case of
endpoint zero uses a hardwired code. Both directions of the equivalence
use that same code and polynomial. The local tests here are arithmetic
measurements. The conversion from point actions to these measurements
is a separate mathematical problem. -/
namespace LinearTest
open Reduction Filter
open scoped Topology
namespace DPRM

theorem dioph_iff_re {n : ℕ} (P : (Fin n → ℕ) → Prop) : Dioph P ↔ REPred P :=
  fin_iff bounded_all P

theorem dioph_iff_re_unary (P : ℕ → Prop) :
    Dioph (fun v : Unit → ℕ => P (v ())) ↔ REPred P := unary_iff bounded_all P

theorem graph {f : ℕ →. ℕ} (hf : Nat.Partrec f) :
    Dioph (fun v : Bool → ℕ => v true ∈ f (v false)) :=
  partrec_dioph bounded_all hf (Dioph.proj_dioph false) (Dioph.proj_dioph true)

theorem recursive_enumerable {P : ℕ → Prop} (h : REPred P) :
    Dioph (fun v : Unit → ℕ => P (v ())) :=
  re_dioph bounded_all h

theorem machine_prefix :
    Dioph {v : Bool → ℕ | PrefixHalts (decodeProgram (v false)) (v true)} :=
  prefix_dioph bounded_all

theorem fixed_polynomial :
    ∃ k, ∃ H : PolyGate.Poly k, ∀ E m, PrefixHalts (decodeProgram E) m ↔
      ∃ y, PolyGate.eval H E m y = 0 := prefix_polynomial bounded_all

theorem fixed_gates :
    ∃ k, ∃ H : PolyGate.Poly k, ∀ E m, PrefixHalts (decodeProgram E) m ↔
      ∃ x : PolyGate.Wire H → ℚ, Registers.Solves (PolyGate.gates H) x ∧
        x (PolyGate.code H) = ↑E ∧ x (PolyGate.endpoint H) = ↑m ∧
        ∀ j, ∃ z : ℤ, x j = ↑z := prefix_gates bounded_all

theorem totality :
    ∃ k, ∃ H : PolyGate.Poly k, ∀ E,
      (∀ j, ((decodeProgram E).eval j).Dom) ↔ ∀ m, ∃ y, PolyGate.eval H E m y = 0 := by
  obtain ⟨k,H,hH⟩ := fixed_polynomial
  refine ⟨k,H,fun E => ⟨fun ht m => (hH E m).mp (fun j _ => ht j),fun hs j => ?_⟩⟩
  exact (hH E j).mpr (hs j) j le_rfl

end DPRM
namespace Arithmetic

/-- A common, input-independent system for halting at zero, with a finite
stability bound for every period and both original arithmetic error scales. -/
theorem halting_tables :
    ∃ k, ∃ H : PolyGate.Poly k, ∀ E L : ℕ, ∀ [NeZero L], 1 < L → E < L →
      (((decodeProgram E).eval 0).Dom ↔
        ∃ (M : ℕ) (_ : NeZero M) (P : Reg H → GateFit.Wire M), GridJoint H L E P) ∧
      (((decodeProgram E).eval 0).Dom ↔
        ∃ (M : ℕ) (_ : NeZero M) (ξ : ℝ) (P : Reg H → GateFit.Wire M), Joint H L E ξ P) ∧
      ∀ J M : ℕ, ∀ [NeZero M] (ξ : ℝ) (P : Reg H → GateFit.Wire M),
        Measurements H J L E ξ P → ξ ≤ 1 / 10^16 → J * ξ ≤ 1 / 10^22 →
        ((decodeProgram E).eval 0).Dom := by
  obtain ⟨k,H,hH⟩ := DPRM.fixed_polynomial
  refine ⟨k,H,fun E L _ hL hE => ?_⟩
  have he := (endpoint_zero (decodeProgram E)).symm.trans (hH E 0)
  exact ⟨he.trans (grid_iff H hL hE),he.trans (measured_iff H hL hE),
    fun _ _ _ _ _ h h₁ h₂ => he.mpr (h.decode hL hE h₁ h₂)⟩

/-- The quantifier over languages is inside the quantifier over the
arithmetic template. The modulus is determined before the period is chosen. -/
theorem re_tables :
    ∃ k, ∃ H : PolyGate.Poly k, ∀ L : List Bool → Prop, REPred L →
    ∃ (e B : List Bool → ℕ) (K : ℕ), Primrec e ∧ Primrec B ∧
      (∀ x, 0 < e x ∧ B x = 2 ^ ((e x).log2 + 1) ∧ 1 < B x ∧ e x < B x ∧
        (B x).log2 ≤ K + 60 * x.length) ∧
      (∀ x, ∀ [NeZero (B x)], (L x ↔
         ∃ (M : ℕ) (_ : NeZero M) (P : Reg H → GateFit.Wire M), GridJoint H (B x) (e x) P) ∧
        (L x ↔ ∃ (M : ℕ) (_ : NeZero M) (ξ : ℝ) (P : Reg H → GateFit.Wire M),
          Joint H (B x) (e x) ξ P)) ∧
      (∀ (J : ℕ) (x : ℕ → List Bool) (M : ℕ → ℕ) [∀ i, NeZero (M i)] [∀ i, NeZero (B (x i))]
          (ξ : ℕ → ℝ) (P : ∀ i, Reg H → GateFit.Wire (M i)),
        (∀ i, Measurements H J (B (x i)) (e (x i)) (ξ i) (P i)) →
        Tendsto ξ atTop (𝓝 0) → ∀ᶠ i in atTop, L (x i)) := by
  obtain ⟨k,H,hH⟩ := halting_tables
  refine ⟨k,H,fun L hL => ?_⟩
  obtain ⟨e,B,K,he,hB,hb,hL'⟩ := input_numbers hL
  have hc (x : List Bool) : L x ↔ ((decodeProgram (e x)).eval 0).Dom :=
    (hL' x 0).symm.trans (endpoint_zero _)
  have hb' (x : List Bool) := (hb x).2.2.2
  refine ⟨e,B,K,he,hB,fun x => ⟨(hb x).1,(hb x).2.1,(hb' x).1,(hb' x).2.1,
    (hb' x).2.2.2.2.1⟩,fun x _ => ?_,fun J x M _ _ ξ P hP hξ => ?_⟩
  · have h := hH _ _ (hb' x).1 (hb' x).2.1
    exact ⟨(hc x).trans h.1,(hc x).trans h.2.1⟩
  · have hj : Tendsto (fun i => (J:ℝ) * ξ i) atTop (𝓝 0) := by
      simpa only [mul_zero] using hξ.const_mul (J:ℝ)
    filter_upwards [hξ.eventually (gt_mem_nhds (show (0:ℝ) < 1 / 10^16 by norm_num)),
      hj.eventually (gt_mem_nhds (show (0:ℝ) < 1 / 10^22 by norm_num))] with i hi hj'
    exact (hc _).mpr ((hH _ _ (hb' (x i)).1 (hb' (x i)).2.1).2.2
      J (M i) (ξ i) (P i) (hP i) hi.le hj'.le)

end Arithmetic
end LinearTest
