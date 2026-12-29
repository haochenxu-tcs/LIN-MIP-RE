import LinearTest.PartrecDioph
import LinearTest.InputNumber
import LinearTest.DiophGate

/-!
# Diophantine representation of the actual machine endpoints

The external input is the finite program number read by
`Reduction.decodeProgram`. Pair the number with an input, run this decoder
and then the universal partial evaluator. Apply bounded quantification to
the resulting halting relation for all inputs strictly below m+1.
-/

namespace LinearTest.DPRM
open Dioph Reduction

variable {α : Type} [Fintype α]

/-- Diophantine description of the domain of a partial recursive function,
at any Diophantine input. -/
theorem domain_dioph (h : BoundedAll) {f : ℕ →. ℕ} (hf : Nat.Partrec f)
    {a : (α → ℕ) → ℕ} (ha : DiophFn a) : Dioph (fun v => (f (a v)).Dom) := by
  have he : Dioph (fun v => ∃ z, z ∈ f (a v)) := by
    apply exists_dioph
    exact partrec_dioph h hf (reindex_diophFn some ha) (proj_dioph none)
  exact Dioph.ext he fun _ => Part.dom_iff_mem.symm

/-- The unary recursively enumerable set theorem. -/
theorem re_dioph (h : BoundedAll) {p : ℕ → Prop} (hp : REPred p) :
    Dioph {v : Unit → ℕ | p (v ())} := by
  unfold REPred at hp
  have h0 := hp.map (Computable.const (0 : ℕ)).to₂
  refine Dioph.ext (domain_dioph h (Partrec.nat_iff.mp h0) (proj_dioph ())) fun v => ?_
  exact ⟨fun hv => hv.1, fun hv => ⟨hv, trivial⟩⟩

private def evaluate (n : ℕ) : Part ℕ :=
  (decodeProgram n.unpair.1).eval n.unpair.2

private theorem evaluate_partrec : Nat.Partrec evaluate :=
  Partrec.nat_iff.mp (Nat.Partrec.Code.eval_part.comp
    (decodeProgram_pr.to_comp.comp (Computable.fst.comp Computable.unpair))
    (Computable.snd.comp Computable.unpair))

theorem halts_dioph (h : BoundedAll) {e j : (α → ℕ) → ℕ}
    (he : DiophFn e) (hj : DiophFn j) :
    Dioph (fun v => ((decodeProgram (e v)).eval (j v)).Dom) := by
  have dh := domain_dioph h evaluate_partrec (pair_dioph he hj)
  simpa only [evaluate, Nat.unpair_pair] using dh

theorem prefix_dioph_at (h : BoundedAll) {e m : (α → ℕ) → ℕ}
    (he : DiophFn e) (hm : DiophFn m) :
    Dioph (fun v => PrefixHalts (decodeProgram (e v)) (m v)) := by
  have dh : Dioph (fun v => ∀ j < m v + 1, ((decodeProgram (e v)).eval j).Dom) := by
    apply h _ _ (add_dioph hm (const_dioph 1))
    exact halts_dioph h (reindex_diophFn some he) (proj_dioph none)
  simpa only [PrefixHalts, Nat.lt_succ_iff] using dh

theorem prefix_dioph (h : BoundedAll) :
    Dioph {v : Bool → ℕ | PrefixHalts (decodeProgram (v false)) (v true)} :=
  prefix_dioph_at h (proj_dioph false) (proj_dioph true)

theorem endpoint_dioph (h : BoundedAll) :
    Dioph {v : Unit → ℕ | PrefixHalts (decodeProgram (v ())) 0} :=
  prefix_dioph_at h (proj_dioph ()) (const_dioph 0)

theorem zero_dioph (h : BoundedAll) :
    Dioph {v : Unit → ℕ | ((decodeProgram (v ())).eval 0).Dom} :=
  halts_dioph h (proj_dioph ()) (const_dioph 0)

/-- A single polynomial describes every program and every halting prefix. -/
theorem prefix_polynomial (h : BoundedAll) :
    ∃ k, ∃ H : PolyGate.Poly k, ∀ E m, PrefixHalts (decodeProgram E) m ↔
      ∃ y, PolyGate.eval H E m y = 0 :=
  PolyGate.of_dioph (fun E m => PrefixHalts (decodeProgram E) m) (prefix_dioph h)

theorem prefix_gates (h : BoundedAll) :
    ∃ k, ∃ H : PolyGate.Poly k, ∀ E m, PrefixHalts (decodeProgram E) m ↔
      ∃ x : PolyGate.Wire H → ℚ, Registers.Solves (PolyGate.gates H) x ∧
        x (PolyGate.code H) = ↑E ∧ x (PolyGate.endpoint H) = ↑m ∧
        ∀ j, ∃ z : ℤ, x j = ↑z :=
  PolyGate.dioph_gates (fun E m => PrefixHalts (decodeProgram E) m) (prefix_dioph h)

end LinearTest.DPRM
