import LinearTest.RunJoint
import LinearTest.HaltingTables

/-! # Direct finite rejection counts and arithmetic soundness
The pointwise checker and the count are computable from finite tables.
No complexity bound for exhaustive enumeration is used. The count
certifies soundness for the fixed polynomial of all input programs.
-/
namespace LinearTest.Run
open Finset Arithmetic Reduction

variable {k M L : ℕ} [NeZero M] [NeZero L] {H : PolyGate.Poly k}
    (D : Tables H L M) (E : ℕ)

def rejected := (univ.filter (fun z => accept D E z = false)).card

theorem frequency :
    rate (accept D E) = (rejected D E : ℝ) / (L^3 * (M : ℝ)^8) := by
  rw [rate_count]
  unfold rejected
  congr 1
  simp only [Sample,Root,Run.Pair,Fintype.card_prod,ZMod.card,Nat.cast_mul]
  ring

theorem count_small (h : 10^22 * rejected D E ≤ L^3 * M^8) :
    rate (accept D E) ≤ 1 / 10^22 := by
  have hm : 0 < (M : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M))
  have hl : 0 < (L : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne L))
  rw [frequency,div_le_div_iff₀ (by positivity) (by norm_num),one_mul,mul_comm]
  exact_mod_cast h

theorem count_sound (hL : 1 < L) (hE : E < L)
    (h : 10^22 * rejected D E ≤ L^3 * M^8) : ∃ y, PolyGate.eval H E 0 y = 0 :=
  decode D E hL hE (count_small D E h)

omit [NeZero M] [NeZero L] in
theorem halting_sound :
    ∃ k, ∃ H : PolyGate.Poly k, ∀ E L : ℕ, ∀ [NeZero L], 1 < L → E < L →
      ∀ (M : ℕ) [NeZero M] (D : Tables H L M),
        10^22 * rejected D E ≤ L^3 * M^8 → ((decodeProgram E).eval 0).Dom := by
  obtain ⟨k,H,hH⟩ := DPRM.fixed_polynomial
  refine ⟨k,H,?_⟩
  intro E L _ hL hE M _ D h
  exact ((endpoint_zero (decodeProgram E)).symm.trans (hH E 0)).mpr
    (count_sound D E hL hE h)

end LinearTest.Run
