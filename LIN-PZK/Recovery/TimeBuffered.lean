import Recovery.TimeRuntime

/-! # Producing the header of the parity compiler from raw coin fields

The only variable-width inputs are the actual bits. The code lane is
captured in the arithmetic subroutine. The generic equality here also
allows the game's description to be definitionally different from a
three-branch table, as long as the three outputs agree at every position.
-/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000
namespace LinearTest.Time.Runtime
open Parity
open Encode (Box unbox enclose translate)
open scoped Classical

variable {I O : Type} {r k L : ℕ}

def pack (k L : ℕ) (a : Test I) : Box I k L :=
  if h : Test.Bounded k L a then enclose _ h else .inl ⟨[],Nat.zero_le _⟩

theorem pack_eq (a : Test I) (h : Test.Bounded k L a) :
    pack k L a = enclose a h := by rw [pack,dif_pos h]

variable (P : Draw.Plan r k O) (name : Draw.Gamma → P.Native) (v : Bits P.t → Test P.Native)
  (hv : ∀ z, Test.Bounded k L (v z))
  (f : Draw.Parameters P.m P.t → Bits k → Arithmetic P.Native P.m k L)
  (p : ℕ) [Fact p.Prime] (j : P.Native)

abbrev tape (p L : ℕ) [Fact p.Prime] := Encode.tape p (Encode.fullWidth P) k L
abbrev bits (p k L : ℕ) [Fact p.Prime] := WordGame.bits (Encode.cap p k L)

def header (x : tape P p L) :
    Bus (Encode.Header (P.Native ⊕ Cell) p k L (bits p k L))
      (Encode.span p (Encode.fullWidth P)) × ℕ :=
  let u := Encode.separate (Encode.fullWidth P) (Encode.slots p) x.1
  let a := build name v hv f u.2.1
  ((fun i => (x.1 i,u.1,u.2.2,.inl j,pack k L (showAt P.pos i.val a),x.2)),a.2)

def execute (x : tape P p L) :
    Encode.answer (P.Native ⊕ Cell) p (Encode.fullWidth P) k L × ℕ :=
  let a := header P name v hv f p j x
  let y := (Encode.conversion p (P.Native ⊕ Cell) k L (bits p k L)).execute _ a.1
  (Program.contents y.1,a.2+y.2)

theorem execute_cost (x : tape P p L) (C : ℕ) (hf : ∀ a w, (f a w).2 ≤ C*(P.m+1)) :
    (execute P name v hv f p j x).2 ≤ maxCoeff*(P.m+1)^maxDegree + C*(P.m+1) +
      4*(39*P.m + 2*P.t + k + 15 + Encode.slots p) := by
  simp only [execute,Program.execute_spec,Encode.conversion_time,Encode.span_eq]
  apply Nat.add_le_add
  · exact cost name v hv f C hf _
  · omega

variable (hf : ∀ a w i, unbox ((f a w).1 i) = Probe.arithmeticColumn P i.val a w)
  (T : Bits (Encode.fullWidth P) → Test P.Alphabet) (y : P.Alphabet)
  (hT : ∀ z, Test.Bounded k L (T z))

include hf in
theorem header_eq (h : T = P.full name (Probe.internal P v)) (hy : y = .inl j)
    (x : tape P p L) :
    (header P name v hv f p j x).1 =
    Encode.feed p (Encode.alphabet P p) T y hT x := by
  subst T y
  funext i
  simp only [header,Encode.feed,build_ok P name v hv f hf,← Probe.symbols_ok P name v p i]
  rw [pack_eq _ (Encode.translated_bound _ _ (hT _))]
  rfl

include hf in
theorem execute_eq (h : T = P.full name (Probe.internal P v)) (hy : y = .inl j)
    (x : tape P p L) :
    (execute P name v hv f p j x).1 =
    Encode.output p (Encode.alphabet P p) T y hT x := by
  simp only [execute,Encode.output,header_eq P name v hv f p j hf T y hT h hy]

end LinearTest.Time.Runtime
