import Recovery.TimeStream
import LinearTest.InputNumber

/-! # Actual binary words produced by hardwiring

The numerical values below specify the semantics of the output tapes.
The machine produces their bits directly. The language recognizer is a
constant of its finite transition table and is never executed at compile time.
-/

namespace LinearTest.Time
open Reduction Nat.Partrec

/-- Numerical value of a little-endian binary word. -/
def value (w : Word) : ℕ := w.foldr Nat.bit 0

theorem value_marker (w : Word) : value (w ++ [true]) = payload w := by
  rw [value, List.foldr_append]
  rfl

theorem payload_zeros (k : ℕ) : payload (List.replicate k false) = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, payload_cons, ih, Nat.bit_val, pow_succ']
    simp

def Canonical (n : ℕ) (y : Word) : Prop := value y = n ∧ y.getLast? = some true

def number (n : ℕ) := if n = 0 then [false] else unpackWord n ++ [true]

theorem number_payload (s : Word) : number (payload s) = s ++ [true] := by
  rw [number, if_neg (payload_pos s).ne', unpack_payload]

theorem number_power (k : ℕ) : number (2^k) = List.replicate k false ++ [true] := by
  rw [← payload_zeros, number_payload]

theorem canonical_marker (s : Word) : Canonical (payload s) (s ++ [true]) := by
  refine ⟨value_marker _, ?_⟩
  simp

theorem number_length (n : ℕ) : (number n).length = n.log2 + 1 := by
  by_cases h : n = 0 <;> simp [number,h,unpackWord]

def template (c : Code) : Template where
  header := [true, false, true] ++ serialize c
  letter := digitFragment
  trailer := serialize (literal []) ++ [true]

def code (c : Code) (x : Word) := programNumber (compactCode c x)

def width (c : Code) (x : Word) := (code c x).log2 + 1

theorem output_eq (c : Code) (x : Word) :
    (template c).output x = number (code c x) := by
  rw [code, programNumber, number_payload, serialize_compactCode]
  simp [Template.output, Template.body, template]

theorem code_canonical (c : Code) (x : Word) :
    Canonical (code c x) (number (code c x)) := by
  rw [code, programNumber, number_payload]
  exact canonical_marker _

theorem modulus_canonical (n : ℕ) :
    Canonical (externalModulus n) (number (externalModulus n)) := by
  rw [externalModulus, ← payload_zeros, number_payload]
  exact canonical_marker _

theorem width_bound (c : Code) (x : Word) :
    width c x ≤ 3 * sizeOf c + 13 + 60 * x.length := by
  have h := programNumber_compact c x
  unfold width code
  omega

theorem machine_output (c : Code) (x : Word) (fuel : ℕ)
    (h : width c x + x.length + 2 ≤ fuel) :
    (template c).machine.eval fuel x =
      some (number (code c x), number (externalModulus (code c x))) := by
  rw [(template c).correct x fuel (by rw [output_eq,number_length];exact h),
    output_eq, Template.mark, number_length, externalModulus, number_power]

theorem hardwire_linear (c : Code) (x : Word) :
    (template c).machine.eval (3 * sizeOf c + 15 + 61 * x.length) x =
      some (number (code c x), number (externalModulus (code c x))) :=
  machine_output c x _ (by have := width_bound c x; omega)

/-- One finite binary transducer and one clock constant per language.
It emits the hardwired program number and the exact external modulus in
parallel within the displayed number of transitions. The tape lengths follow
from canonical binary form and the separate bound on the address width. -/
theorem input_numbers_linear {A : Word → Prop} (hA : REPred A) :
    ∃ (e L : Word → ℕ) (T : Stream) (K : ℕ), Primrec e ∧ Primrec L ∧
      (∀ x, T.eval (K + 2 + 61 * x.length) x = some (number (e x),number (L x))) ∧
      (∀ x, Canonical (e x) (number (e x)) ∧ Canonical (L x) (number (L x))) ∧
      (∀ x, 0 < e x ∧ L x = 2 ^ ((e x).log2 + 1) ∧ L x = 2 ^ Nat.clog 2 (e x + 1) ∧
        1 < L x ∧ e x < L x ∧ L x ≤ 2 * e x ∧ (∀ k : ℕ, L x ≤ 2 ^ k ↔ e x < 2 ^ k) ∧
        (L x).log2 ≤ K + 60 * x.length ∧ (e x).testBit ((L x).log2 - 1) = true) ∧
      ∀ x m, PrefixHalts (Reduction.decodeProgram (e x)) m ↔ A x := by
  obtain ⟨c, _, hc, _, _, he⟩ := binary_hardwire hA
  have hp : Primrec (code c) := programNumber_pr.comp hc
  refine ⟨code c, fun x => externalModulus (code c x), (template c).machine,
    3 * sizeOf c + 13, hp, externalModulus_pr.comp hp, ?_, ?_, ?_, ?_⟩
  · exact fun x => hardwire_linear c x
  · exact fun x => ⟨code_canonical c x, modulus_canonical _⟩
  · intro x
    have hx : 0 < code c x := programNumber_pos _
    refine ⟨hx, rfl, external_formula hx, external_gt_one _, external_gt _,
      external_le_twice hx, external_least hx, ?_, program_marker _⟩
    rw [external_log2]
    exact width_bound c x
  · intro x m
    rw [code, decode_programNumber, he]

end LinearTest.Time
