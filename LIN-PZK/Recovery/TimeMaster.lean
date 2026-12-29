import Recovery.TimeHardwire
import Recovery.TimePlan
import LinearTest.TableRE

/-! # The timed reduction as far as the arithmetic bit-table problem

The fixed polynomial is chosen before the language. On an input word
the transducer supplies the actual code bits used by all subsequent scans.
The tape for the modulus is certified separately. One run of every address
program plus one run of the acceptance predicate costs at most a fixed
multiple of the width plus one. Both directions of both table assertions
refer to this very plan. No assertion about a parity game's gap is used.
-/
noncomputable section
namespace LinearTest.Time
open Table8 Parity Reduction
open scoped BigOperators

def unpack (w : Word) : Digits w.length := w.get

theorem read_unpack (w : Word) : read (unpack w) = value w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [read_next]
    change b.toNat + 2*read (unpack w) = Nat.bit b (value w)
    rw [ih,Nat.bit_val]
    cases b <;> simp [add_comm]

variable {k : ℕ} (H : PolyGate.Poly k)

def cost (n : ℕ) := (checker H).time n + ∑ j, (query H j).time n
def constant := (checker H).coeff + ∑ j, (query H j).coeff

theorem cost_linear (n : ℕ) : cost H n ≤ constant H * (n+1) := by
  rw [cost,constant,add_mul,Finset.sum_mul]
  exact Nat.add_le_add (checker_linear H n) (Finset.sum_le_sum fun j _ => query_linear H j n)

theorem run_buffers {m : ℕ} (hm : 0 < m) (d : Digits m) (v : Draw.Parameters m 0)
    (w : Bits (arity H)) :
    let x := load H d v w
    let accept := (checker H).execute m x
    let label := fun j => (query H j).execute m x
    let P := plan H hm (num d)
    (accept.2 + ∑ j, (label j).2) ≤ constant H * (m+1) ∧
      (∀ i, Program.contents accept.1 i = P.accept v w) ∧
      ∀ j, num (Program.contents (label j).1) = P.addressAt v j := by
  simp only [Program.execute_spec,Program.buffer_eq]
  exact ⟨cost_linear H m,checker_ok H hm d v w,query_ok H hm d v w⟩

theorem timed_tables :
    ∃ k, ∃ H : PolyGate.Poly k, ∀ A : Word → Prop, REPred A →
    ∃ (e L : Word → ℕ) (T : Stream) (K : ℕ), Primrec e ∧ Primrec L ∧
      ∀ x, 0 < e x ∧ L x = 2 ^ ((e x).log2 + 1) ∧
      T.eval (K + 2 + 61*x.length) x = some (number (e x),number (L x)) ∧
      Canonical (e x) (number (e x)) ∧ Canonical (L x) (number (L x)) ∧
      (number (e x)).length ≤ K + 60*x.length ∧
      cost H (number (e x)).length ≤ constant H * (K + 60*x.length + 1) ∧
      ∃ hm : 0 < (number (e x)).length,
      let d := unpack (number (e x))
      let P := plan H hm (num d)
      (num d).val = e x ∧
      (A x ↔ Yes H P) ∧ (¬ A x ↔ No H P) ∧
      ∀ (v : Draw.Parameters (number (e x)).length 0) (w : Bits (arity H)),
      (∀ i, (checker H).eval _ (load H d v w) i = P.accept v w) ∧
      ∀ j, (query H j).run (load H d v w) = P.addressAt v j := by
  obtain ⟨k,H,hH⟩ := halting_bits
  refine ⟨k,H,fun A hA => ?_⟩
  obtain ⟨e,L,T,K,he,hL,hT,hC,hB,hh⟩ := input_numbers_linear hA
  refine ⟨e,L,T,K,he,hL,fun x => ?_⟩
  obtain ⟨hp,hpow,_,_,_,_,_,hlen,_⟩ := hB x
  rw [hpow,Nat.log2_two_pow,← number_length] at hlen
  have hm : 0 < (number (e x)).length := by rw [number_length]; omega
  have ht := (cost_linear H _).trans
    (Nat.mul_le_mul_left _ (Nat.succ_le_succ hlen))
  have hc : (num (unpack (number (e x)))).val = e x := by
    rw [num_val,read_unpack]
    exact (hC x).1.1
  have h := hH _ hm (num (unpack (number (e x))))
  rw [hc] at h
  have hx := (hh x 0).symm.trans (endpoint_zero _)
  exact ⟨hp,hpow,hT x,(hC x).1,(hC x).2,hlen,ht,hm,hc,hx.trans h.1,
    (not_congr hx).trans h.2,fun v w => ⟨checker_ok H hm _ v w,query_ok H hm _ v w⟩⟩

end LinearTest.Time
