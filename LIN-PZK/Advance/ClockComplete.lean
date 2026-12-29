import Advance.ClockTime

/-! Whole-trial time bound, primitive recursive output and equality
of score ranges. The game-theoretic soundness gap is a separate issue. -/
noncomputable section
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 2500000
namespace LinearTest.Time.Clock
open Table8 Parity Encode Structural Reduction
open scoped Classical

variable {a : ℕ} (H : PolyGate.Poly a) {U : Type} [Fintype U]
    (A : Hon.System 8 (arity H) (Tokens H) U)
    (p : ℕ) [Fact p.Prime]

abbrev output := OutCol p (0+A.time) (arity H) (Structural.width H A) (bits H A p) (alphabet H U)
abbrev size (m : ℕ) := count m (0+A.time) (arity H) (slots p) (bits H A p)

theorem timed :
    ∃ q : Verifier H A p, ∀ W : Word → Prop, REPred W →
    ∃ (e M : Word → ℕ) (T : Stream) (K : ℕ),
      Primrec e ∧ Primrec M ∧
      (∀ u : output H A p → ℕ, Primrec₂ (fun x : Word => fun r : ℕ =>
        List.ofFn (fun i => u (Program.contents (communicate p q (digits (e x))
          (fun j => Flat.bits r j.val)).1 i)))) ∧
      ∀ x, T.eval (K + 2 + 61*x.length) x = some (number (e x),number (M x)) ∧
        (W x ↔ ((decodeProgram (e x)).eval 0).Dom) ∧
        M x = 2^((e x).log2+1) ∧
        List.ofFn (digits (e x)) = number (e x) ∧
        (e x).log2+1 ≤ K + 60*x.length ∧
        (∀ (z : Bits (size H A p ((e x).log2+1))) (a : Digits 4) (c : Bool),
          let d := digits (e x)
          let h := Nat.succ_pos (e x).log2
          let r := checkReply p q h d z a c
          r.1 = accepts ((Program.contents (communicate p q d z).1 ⟨0,h⟩).2.2) a c ∧
          r.2 ≤ budget p q (K + 60*x.length)) ∧
        Set.range (evaluate p q (Nat.succ_pos _) (digits (e x))) =
          Set.range (Game.score (G:=(presentation H A).verifier p (e x))) := by
  obtain ⟨q,hq⟩ := machine H A p
  refine ⟨q,fun W hW => ?_⟩
  obtain ⟨e,M,T,K,he,hM,hT,hC,hb,hh⟩ := input_numbers_linear hW
  refine ⟨e,M,T,K,he,hM,fun u => table_pr p q e he u,fun x => ?_⟩
  obtain ⟨_,hpow,_,_,_,_,_,hlen,_⟩ := hb x
  rw [hpow,Nat.log2_two_pow] at hlen
  refine ⟨hT x,(hh x 0).symm.trans (endpoint_zero _),hpow,digits_list _,hlen,
    fun z a c => checkReply_ok p q _ _ z a c hlen,?_⟩
  rw [evaluate_eq]
  exact (hq (e x) (hC x).1).2

end LinearTest.Time.Clock
