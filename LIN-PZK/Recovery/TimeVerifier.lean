import Recovery.TimeInstance
import Recovery.TimeMaster

/-! # Binary inputs, physical coin tapes and scores of the machine games -/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2200000
namespace LinearTest.Time.Structural
open Table8 Parity Finset Reduction
open scoped Classical BigOperators

def digits (i : ℕ) : Digits (i.log2+1) :=
  (number_length i) ▸ unpack (number i)

private theorem read_cast {m n : ℕ} (h : m = n) (e : Digits m) :
    read (m:=n) (h ▸ e) = read e := by subst n; rfl

theorem digits_ok (i : ℕ) (hi : Canonical i (number i)) :
    num (digits i) = (i : R (i.log2+1)) := by
  rw [num,digits,read_cast,read_unpack,hi.1]

variable {k : ℕ} (H : PolyGate.Poly k) {U : Type} [Fintype U]
    (A : Hon.System 8 (arity H) (Tokens H) U)
    (p : ℕ) [Fact p.Prime]

/-- The physical verifier at the exact same machine index. Its first
input is supplied by the transducer. The marker and structural word
source do not depend on that input. -/
theorem on_code (i : ℕ) (hi : Canonical i (number i))
    (S : Game.Strategy ((presentation H A).verifier p i)) :
    let P := A.pad (machines H) i
    let D := presentation H A
    (𝔼 z : tape H A i p, 𝔼 c, Encode.interpreted p (Encode.alphabet P p)
      (D.tests i) (D.y i) S ((Encode.ordered p _ _).symm z)
      (run H A i (digits i) p z).1 c) = Game.score S := by
  have hF : (A.pad (machines H) i).Fixed (univ.image Table8.move) :=
    Draw.padded_fixed A.time (Hon.Aux 8 (Tokens H) U) (instancePlan H i)
      (Table8.steps H (Nat.succ_pos _) i)
  have hb := (A.pad (machines H) i).full_bounded ((presentation H A).name i)
    ((presentation H A).v i) hF (A.le_span templateWidth) ((presentation H A).bounded i)
  have ho (z : tape H A i p) := run_exact H A i (digits i) p (digits_ok i hi) z hb
  simp only [ho]
  exact score A (machines H) templateWidth p i hF (le_refl _) S

theorem bound_mono : Monotone (bound H A p) := by
  intro a b h
  unfold bound
  exact Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ h) _))
    (Nat.mul_le_mul_left _ (Nat.succ_le_succ h))) (Nat.mul_le_mul_left _ (by omega))

theorem timed_verifier {B : Word → Prop} (hB : REPred B) :
    ∃ (e L : Word → ℕ) (T : Stream) (K : ℕ), Primrec e ∧ Primrec L ∧
    ∀ x, T.eval (K + 2 + 61*x.length) x = some (number (e x), number (L x)) ∧
      (B x ↔ ((Reduction.decodeProgram (e x)).eval 0).Dom) ∧
      Canonical (e x) (number (e x)) ∧ L x = 2^((e x).log2+1) ∧
      (∀ z, (run H A (e x) (digits (e x)) p z).2 ≤ bound H A p (K + 60*x.length)) ∧
      ∀ S : Game.Strategy ((presentation H A).verifier p (e x)),
      let P := A.pad (machines H) (e x)
      let D := presentation H A
      (𝔼 z : tape H A (e x) p, 𝔼 c, Encode.interpreted p (Encode.alphabet P p)
        (D.tests (e x)) (D.y (e x)) S ((Encode.ordered p _ _).symm z)
        (run H A (e x) (digits (e x)) p z).1 c) = Game.score S := by
  obtain ⟨e,L,T,K,he,hL,hT,hC,hb,hh⟩ := input_numbers_linear hB
  refine ⟨e,L,T,K,he,hL,fun x => ?_⟩
  obtain ⟨_,hpow,_,_,_,_,_,hlen,_⟩ := hb x
  rw [hpow,Nat.log2_two_pow] at hlen
  refine ⟨hT x,(hh x 0).symm.trans (endpoint_zero _),(hC x).1,hpow,?_,on_code H A p _ (hC x).1⟩
  exact fun z => (run_cost H A _ _ _ z).trans (bound_mono H A p hlen)

end LinearTest.Time.Structural
