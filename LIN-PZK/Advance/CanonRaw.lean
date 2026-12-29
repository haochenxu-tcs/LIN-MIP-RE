import Advance.CanonPayload
import Advance.ExposeScanner

/-! Uniform construction on every raw binary program string.
The high marker is appended by a fixed two-output stream.
A single scan device supplies both the row oracle and the scored trial. -/
noncomputable section
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 1750000
namespace LinearTest.Time.Clock
open Table8 Parity Encode Structural Reduction
open scoped Classical

variable {a : ℕ} (H : PolyGate.Poly a) {U : Type} [Fintype U]
    (A : Hon.System 8 (arity H) (Tokens H) U) (p : ℕ) [Fact p.Prime]

def Raw (G : ℕ → Game.LCS) : Prop :=
  ∃ q : Verifier H A p, ∀ w : Word,
    let i := payload w
    marker.machine.eval (2*w.length+3) w =
      some (number i,number (2^(w.length+1))) ∧
    i.log2 = w.length ∧
    List.ofFn (digits i) = w ++ [true] ∧
    (∃ h : ValidScanner q i, Nonempty (Canon.Models (scanner q i h) (G i))) ∧
    (∀ (z : SourceBits H A p i) (a : Digits 4) (c : Bool),
      let d := digits i
      let r := checkReply p q (Nat.succ_pos _) d z a c
      r.1 = accepts ((Program.contents (communicate p q d z).1
        ⟨0,Nat.succ_pos _⟩).2.2) a c ∧
      r.2 ≤ budget p q (w.length+1) ∧
      ∀ j : Fin 4,
        (communicate p (ask p q j) d z).2 ≤ budget p q (w.length+1) + 2*(w.length+2)) ∧
    Set.range (evaluate p q (Nat.succ_pos _) (digits i)) =
      Set.range (Game.score (G:=G i))

theorem raw : Raw H A p ((presentation H A).verifier p) := by
  obtain ⟨q,hq⟩ := scanner_exact H A p
  refine ⟨q,fun w => ?_⟩
  obtain ⟨h,⟨a,_⟩,hs⟩ := hq _ (marker_valid w)
  refine ⟨marker_eval w,payload_log2 w,(digits_list _).trans (number_payload w),
    ⟨h,⟨a⟩⟩,fun z a c => ?_,hs⟩
  have hlen : (payload w).log2 + 1 ≤ w.length+1 := by rw [payload_log2]
  have ht := checkReply_ok p q (Nat.succ_pos _) (digits (payload w)) z a c hlen
  refine ⟨ht.1,ht.2,fun j => ?_⟩
  rw [query_cost]
  have hc : (communicate p q (digits (payload w)) z).2 ≤
      budget p q (w.length+1) := by
    apply le_trans _ ht.2
    unfold checkReply
    simp only
    omega
  exact Nat.add_le_add hc (Nat.mul_le_mul_left _ (Nat.succ_le_succ hlen))

theorem raw_of_eq (G : ℕ → Game.LCS)
    (h : ∀ i, G i = (presentation H A).verifier p i) : Raw H A p G := by
  rw [funext h]
  exact raw H A p

end LinearTest.Time.Clock
