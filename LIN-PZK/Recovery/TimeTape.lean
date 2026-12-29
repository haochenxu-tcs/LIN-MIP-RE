import Recovery.TimePacket
import LinearTest.DrawTape

/-! # Four external branches on the original flat tapes
Use an injective encoding of external group elements by their matrices.
The native labels here come from the fixed 4-bit table. On failure the
word is empty, just as in Draw.block.
-/
noncomputable section
namespace LinearTest.Time
open Parity

abbrev Name (m : ℕ) := Draw.Gamma ⊕ Mat m

variable {m : ℕ}

def external (g : Draw.GroupAt m) : Name m := .inr g.val

theorem external_injective (m : ℕ) : Function.Injective (@external m) := by
  intro g h e
  exact Subtype.ext (Sum.inr.inj e)

def raw (v : Option (Mat m × Mat m × Mat m)) : Test (Name m) :=
  v.elim (.raw []) fun p => .raw [(.inr p.1,true),(.inr p.2.1,true),(.inr p.2.2,false)]

def branchPair (a b : Bits (9*m)) : Test (Name m) :=
  raw (unpackPacket (pairProgram.eval m (zip (lanes m a) (lanes m b))))

def branchPower (a : Bits m) (b : Bits (9*m)) : Test (Name m) :=
  raw (unpackPacket (powerProgram.eval m (zip a (lanes m b))))

def branchFixed (a : Bits 4) (b : Bits (9*m)) : Test (Name m) :=
  raw (unpackPacket ((fixedProgram a).eval m (lanes m b)))

def branchAnchor (a : Bits 4) : Test (Name m) :=
  let A := matrix ((Program.anchorLabel a).eval m (fun _ => ()))
  .raw [(.inl (Draw.choose a),true),(.inr A,false)]

theorem branchPair_ok (hm : 0 < m) : @branchPair m = Draw.both external := by
  funext a b
  rw [branchPair,pair_packet hm,Draw.both]
  cases Draw.draw a
  · rfl
  · simp only [Option.elim_some,Draw.right]
    cases Draw.draw b <;> rfl

theorem branchPower_ok (hm : 0 < m) :
    @branchPower m = Draw.powers external (Draw.generator m) := by
  funext a b
  rw [branchPower,power_packet hm,Draw.powers,Draw.right]
  cases Draw.draw b <;> rfl

theorem branchFixed_ok (hm : 0 < m) :
    @branchFixed m = Draw.fixedGen external Draw.choose := by
  funext a b
  rw [branchFixed,fixed_packet hm,Draw.fixedGen,Draw.right]
  cases Draw.draw b <;> rfl

theorem branchAnchor_ok (m : ℕ) :
    @branchAnchor m = Draw.anchor external Sum.inl Draw.choose := by
  funext a
  simp only [branchAnchor,Program.anchor_ok]
  rfl

def blockScan (m : ℕ) : Bits (Draw.length m) → Test (Name m) :=
  Draw.mix (Draw.mix (Draw.joinTests branchPair) (Draw.joinTests branchPower))
    (Draw.mix (Draw.joinTests branchFixed) branchAnchor)

theorem block_ok (hm : 0 < m) :
    blockScan m = Draw.block external Sum.inl Draw.choose (Draw.generator m) := by
  rw [blockScan,branchPair_ok hm,branchPower_ok hm,branchFixed_ok hm,branchAnchor_ok]
  rfl

/-- The choice of scan program depends only on fixed selector bits.
The cost counts the arithmetic scans after the permutation of the
37m+11 random bits into the lanes of Draw.block. -/
abbrev Branch := Bool ⊕ Bits 4 ⊕ Bits 4
abbrev Job := Σ A B, Program A B

def job : Branch → Job
  | .inl false => ⟨_,_,pairProgram⟩
  | .inl true => ⟨_,_,powerProgram⟩
  | .inr (.inl b) => ⟨_,_,fixedProgram b⟩
  | .inr (.inr b) => ⟨Unit,_,Program.anchorLabel b⟩

def work (b : Branch) (n : ℕ) := (job b).2.2.time n

def maxCoeff : ℕ := Finset.univ.sup fun b => (job b).2.2.coeff
def maxDegree : ℕ := Finset.univ.sup fun b => (job b).2.2.degree

theorem block_time (b : Branch) (n : ℕ) :
    work b n ≤ maxCoeff * (n+1)^maxDegree := by
  have hc : (job b).2.2.coeff ≤ maxCoeff :=
    Finset.le_sup (s := Finset.univ) (f := fun t => (job t).2.2.coeff) (Finset.mem_univ b)
  have hd : (job b).2.2.degree ≤ maxDegree :=
    Finset.le_sup (s := Finset.univ) (f := fun t => (job t).2.2.degree) (Finset.mem_univ b)
  exact ((job b).2.2.polynomial n).trans
    (Nat.mul_le_mul hc (Nat.pow_le_pow_right (Nat.succ_pos _) hd))

end LinearTest.Time
