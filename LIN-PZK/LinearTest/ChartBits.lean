import LinearTest.ChartTape
import LinearTest.BitTable
import LinearTest.RunBins

/-! # Encoding finite table alphabets as parallel bit tables

All bits of a cell have the same type and translate. Every bit string
decodes, so no side assumption of legal encodings is needed in soundness. -/
noncomputable section
namespace LinearTest.ChartsRecovery
open Finset
open scoped Classical BigOperators

variable {r n q M : ℕ} {I L : Type} (D : I → Shape r) (Q : Tape r I L)

def index (k n : ℕ) := @finProdFinEquiv k n

def binary (decode : (Fin n → Bool) → L) : Tape r I Bool where
  J := Q.J × Fin n
  Ω := Q.Ω
  ty j := Q.ty j.1
  ar ω := Q.ar ω * n
  name ω j := (Q.name ω ((index (Q.ar ω) n).symm j).1, ((index (Q.ar ω) n).symm j).2)
  off ω j := Q.off ω ((index (Q.ar ω) n).symm j).1
  accept ω z := Q.accept ω fun k => decode fun t => z (index (Q.ar ω) n (k,t))

variable (decode : (Fin n → Bool) → L)

theorem bounded_bits {F : Finset (Fin r → ℤ)} (h : Limited Q q F) :
    Limited (binary Q decode) (q*n) F :=
  fun ω => ⟨Nat.mul_le_mul_right n (h ω).1,fun _ => (h ω).2 _⟩

def unpack (g : Tape.Tables D (binary Q decode) M) : Tape.Tables D Q M :=
  fun j x => decode fun t => g (j,t) x

def pack (encode : L → Fin n → Bool) (f : Tape.Tables D Q M) : Tape.Tables D (binary Q decode) M :=
  fun j x => encode (f j.1 x) j.2

theorem unpack_pack (encode : L → Fin n → Bool) (h : Function.LeftInverse decode encode)
    (f : Tape.Tables D Q M) : unpack D Q decode (pack D Q decode encode f) = f :=
  funext fun j => funext fun x => h (f j x)

theorem binary_law [NeZero M] (g : Tape.Tables D (binary Q decode) M) :
    joint D (binary Q decode) M g = joint D Q M (unpack D Q decode g) := by
  simp only [joint,torusLoss,binary,unpack]
  apply expect_congr rfl
  intro ω _
  apply congrArg rate
  funext a
  apply congrArg (Q.accept ω)
  funext k
  apply congrArg decode
  funext t
  rw [Equiv.symm_apply_apply]

theorem pack_law [NeZero M] (encode : L → Fin n → Bool)
    (h : Function.LeftInverse decode encode) (f : Tape.Tables D Q M) :
    joint D (binary Q decode) M (pack D Q decode encode f) = joint D Q M f := by
  rw [binary_law,unpack_pack _ _ _ _ h]

def decodeBin {N : ℕ} [NeZero N] (x : Fin n → Bool) : Fin N :=
  Fin.ofNat' N (Flat.bitsEquiv n x).val

def encodeBin {N : ℕ} (h : N ≤ 2^n) (b : Fin N) : Fin n → Bool :=
  (Flat.bitsEquiv n).symm (Fin.castLE h b)

theorem decode_encode {N : ℕ} [NeZero N] (h : N ≤ 2^n) :
    Function.LeftInverse (decodeBin (n := n) (N := N)) (encodeBin h) := by
  intro x
  apply Fin.ext
  simp [decodeBin,encodeBin,Nat.mod_eq_of_lt x.isLt]

theorem circle_encoding :
    ∃ f : Run.CircleBin → Fin 50 → Bool, Function.LeftInverse decodeBin f :=
  ⟨encodeBin (by decide),decode_encode _⟩

theorem lift_encoding :
    ∃ f : Run.LiftBin → Fin 51 → Bool, Function.LeftInverse decodeBin f :=
  ⟨encodeBin (by decide),decode_encode _⟩

end LinearTest.ChartsRecovery
