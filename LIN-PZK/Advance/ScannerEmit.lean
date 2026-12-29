import Advance.ScannerTransition

/-! Both numerical outputs are primitive recursive as a consequence
of the actual transition table and fuel bound alone. -/
noncomputable section
set_option maxHeartbeats 480000
namespace LinearTest.Time.Clock
open Reduction Primrec

theorem binary_value_pr : Primrec value := by
  have hto : Primrec Bool.toNat := by
    refine (Primrec.cond .id (const 1) (const 0)).of_eq ?_
    intro b
    cases b <;> rfl
  have hbit : Primrec₂ Nat.bit := by
    refine Primrec₂.mk ((nat_add.comp (nat_mul.comp (const 2) snd) (hto.comp fst)).of_eq ?_)
    exact fun p => (Nat.bit_val _ _).symm
  exact list_foldr (h := fun _ p => Nat.bit p.1 p.2) .id (const 0)
    (Primrec₂.mk (hbit.comp (fst.comp snd) (snd.comp snd)))

private theorem high_bit {i j : ℕ} (lo : 2^j ≤ i) (hi : i < 2^(j+1)) :
    i.testBit j = true := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le lo
  rw [Nat.pow_succ] at hi
  rw [Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow (show s < 2^j by omega)]
  rfl

theorem number_value (i : ℕ) : value (number i) = i := by
  by_cases hi : i = 0
  · subst i; rfl
  rw [number,if_neg hi,value_marker]
  have hw : (unpackWord i).length = i.log2 := List.length_ofFn
  apply Nat.eq_of_testBit_eq
  intro j
  rcases lt_trichotomy j i.log2 with h | h | h
  · rw [payload_digit _ _ (h.trans_eq hw.symm)]
    simp [unpackWord,Flat.bits]
  · subst j
    have hm := payload_marker (unpackWord i)
    rw [hw] at hm
    exact hm.trans (high_bit (Nat.log2_self_le hi) ((Nat.log2_lt hi).mp (by omega))).symm
  · have hb := (payload_bounds (unpackWord i)).2
    rw [hw] at hb
    exact (Nat.testBit_lt_two_pow (hb.trans_le
      (Nat.pow_le_pow_right (by decide) h))).trans
        (Nat.testBit_lt_two_pow ((Nat.log2_lt hi).mp h)).symm

theorem output_pr (T : Stream) (K : ℕ) :
    Primrec (fun x : Word => T.eval (K+2+61*x.length) x) :=
  (streamEval_pr T).comp (nat_add.comp (const (K+2))
    (nat_mul.comp (const 61) list_length)) .id

variable {T : Stream} {K : ℕ} {e M : Word → ℕ}
    (hT : ∀ x, T.eval (K+2+61*x.length) x = some (number (e x),number (M x)))

include hT

theorem emitted_words : Primrec (fun x => (number (e x),number (M x))) :=
  option_some_iff.mp ((output_pr T K).of_eq hT)

theorem emitted_pr (hC : ∀ x, Canonical (e x) (number (e x))) : Primrec e :=
  (binary_value_pr.comp (fst.comp (emitted_words hT))).of_eq fun x => (hC x).1

theorem emitted_index : Primrec e :=
  (binary_value_pr.comp (fst.comp (emitted_words hT))).of_eq fun _ => number_value _

theorem emitted_modulus : Primrec M :=
  (binary_value_pr.comp (snd.comp (emitted_words hT))).of_eq fun _ => number_value _

end LinearTest.Time.Clock
