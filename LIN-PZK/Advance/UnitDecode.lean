import Advance.UnitVariables
import LinearTest.TableRE
import LinearTest.DrawPadded

/-! An exact solution whose entries are read from a single supplied
bit table. No universality or halting assumption is involved. -/
noncomputable section
namespace LinearTest.Arithmetic.Decoder
open PolyGate ChartsRecovery Table8
open scoped Classical
set_option maxHeartbeats 300000

variable {k m M E L : ℕ} [NeZero M] [NeZero L]

/-- All entries, including auxiliary wires, use the same nonzero scale.
The recorded rational values solve the scaled circuit and agree with the
fitted real frequencies. The integer ratios solve the original gates. -/
structure Certified (H : Poly k) (E : ℕ) (P : Reg H → GateFit.Wire M) : Prop where
  scale : (P .scale).w ≠ 0
  ratios : ∀ j, quotient P j = (wires P j : ℝ)
  integer : Registers.Solves (zeroGates H) (fun j => (wires P j : ℚ))
  code : wires P (PolyGate.code H) = E
  endpoint : wires P (PolyGate.endpoint H) = 0
  input : ∀ i, wires P (loc H (.var i)) = (numbers H (wires P) i : ℤ)
  witness : eval H E 0 (numbers H (wires P)) = 0
  scaled : ∃ r : Reg H → ℚ, Registers.Solves (Circuit H) r ∧
      (∀ j, (r j : ℝ) = 1024 * (P j).w) ∧
      ∀ j, Registers.decode r j = (wires P j : ℚ)

theorem measured {H : Poly k} {P : Reg H → GateFit.Wire M}
    (h : Measurements H 1 L E (1 / 10^22) P) (hL : 1 < L) (hE : E < L) :
    Certified H E P := by
  obtain ⟨hd,hq,hs,hc,hr⟩ := measurements h hL hE
  obtain ⟨he,ha,hy⟩ := integer_witness H _ hs hc
  exact ⟨hd,hq,hs,hc,he,ha,hy,hr⟩

theorem tested {H : Poly k} (D : Run.Tables H L M) (s : ZMod L)
    (hL : 1 < L) (hE : E < L) (h : Run.rate (Run.acceptAt D E s) ≤ 1/10^22) :
    Certified H E (fun i => (D.P i).read) :=
  measured (Run.measurementsAt D E s h (by norm_num)) hL hE

variable (H : Poly k) (hm : 0 < m) (a : Draw.Residue m)

def from_bits (f : Tape.Tables layout (plan H hm a).target M) :
    Reg H → GateFit.Wire M :=
  let g := Table8.decodeProgram layout (view H) move hm a (decideAt H a) f
  fun i => ((tables H g).P i).read

theorem from_bits_certified (f : Tape.Tables layout (plan H hm a).target M)
    (h : joint layout (plan H hm a).target M f ≤ 1/10^22) :
    Certified H a.val (from_bits H hm a f) := by
  let g := Table8.decodeProgram layout (view H) move hm a (decideAt H a) f
  have he : joint layout (plan H hm a).target M f =
      Run.rate (Run.acceptAt (tables H g) a.val 0) :=
    (program_decode layout (view H) move hm a (decideAt H a) f).trans (table_law H g a)
  exact tested (tables H g) 0 (one_lt_pow₀ (by decide) hm.ne') a.val_lt
    (he.symm.le.trans h)

def read (i : ℕ) (f : Tape.Tables layout (instancePlan H i).target M) :
    Reg H → GateFit.Wire M :=
  from_bits H (Nat.succ_pos i.log2) (i : ZMod (2^(i.log2+1))) f

theorem padded (t : ℕ) (U : Type) [Fintype U] (i : ℕ)
    (f : Tape.Tables layout (Draw.padded t U (instancePlan H i)).target M)
    (h : joint layout (Draw.padded t U (instancePlan H i)).target M f ≤ 1/10^22) :
    Certified H i (read H i f) := by
  rw [Draw.padded_law] at h
  have he := from_bits_certified H (Nat.succ_pos i.log2) (i : ZMod (2^(i.log2+1))) f h
  rw [ZMod.val_natCast,Nat.mod_eq_of_lt (Nat.lt_log2_self (n := i))] at he
  exact he

end LinearTest.Arithmetic.Decoder
