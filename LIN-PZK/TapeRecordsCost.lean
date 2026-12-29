import TapeRecordsRun
import Driver
import Implementation

/-!
# Public representative searches and the uniform clock

The numeric names produced by the five expressions stay local. The
representatives sent to the players need t+8 and t+10 bits respectively.
The cost charges a fresh execution at every comparison, including repeated
executions on the same source tape. The bound is uniform in both typed
alphabets.
-/

namespace PZK.TapeRecord
open LinearTest Game Parity Binary Finset
attribute [local irreducible] budgetCoeff plans

variable {R V : Type} [DecidableEq R] [DecidableEq V] {t : ℕ}
  (s : Bits t → TapeRecord R V)

def names (c : ℕ) : Reader := fun j => ((execute s j).name, runtime s c j)
def labels (c : ℕ) : Reader := fun n => ((execute s (n/4)).label (col n), runtime s c (n/4))

def draw (j : ℕ) := (scan (names s 0) j (2^(t+8))).1
def port (j a : ℕ) := (scan (labels s 0) (4*j+a) (4*2^(t+8))).1

theorem run_draw (c j : ℕ) : (scan (names s c) j (2^(t+8))).1 = draw s j := by
  rw [draw,scan_rep,scan_rep]
  rfl

theorem run_port (c j a : ℕ) :
    (scan (labels s c) (4*j+a) (4*2^(t+8))).1 = port s j a := by
  rw [port,scan_rep,scan_rep]
  rfl

section Correct
variable {s} {G : LCS} (m : Models s G)

theorem Models.draw_eq (j : ℕ) :
    draw s j = Canon.rep (descriptorSampler m.game).name (2^(t+8)) j := by
  have hn : (fun i => [(names s 0 i).1]) = (descriptorSampler m.game).name := by
    funext i
    rw [(descriptor_compiled m.game m.four).name]
    simp only [names,m.execute_eq]
  rw [draw,scan_rep,hn]

theorem Models.port_eq (j a : ℕ) :
    TapeRecord.port s j a = (descriptorSampler m.game).columnID j a := by
  have hl : (fun i => [(labels s 0 i).1]) = (descriptorSampler m.game).pairs := by
    funext i
    rw [Canon.Sampler.pairs,(descriptor_compiled m.game m.four).label]
    simp only [labels,m.execute_eq,col,Nat.mod_mod]
  rw [TapeRecord.port,scan_rep,hl]
  rfl

theorem Models.draw_tape (x : Bits (t+8)) :
    draw s (Flat.bitsEquiv _ x).val = ((descriptorSampler m.game).game.draw x).val :=
  m.draw_eq _

theorem Models.port_public (r : Fin (descriptorSampler m.game).game.rows)
    (a : Fin ((descriptorSampler m.game).game.arity r)) :
    TapeRecord.port s r.val a.val = ((descriptorSampler m.game).game.port r a).val :=
  m.port_eq _ _

end Correct

/-- One complete draw scan for each possible public row tape, one complete
port scan for each possible public pair, and the local record at each tape. -/
def total (c : ℕ) :=
  allCharges (names s c) (labels s c) (2^(t+8)) +
    ∑ j ∈ range (2^(t+8)), runtime s c j

theorem total_bound (c : ℕ) :
    let N := 2^(t+8)
    let B := localBudget t c
    total s c ≤ 5*N*((4*N+1)*(3*B+8*N+2)) + N*B := by
  intro N B
  have h : budgetCoeff plans * (t+2) ≤ B :=
    (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide : 2 ≠ 0) _)).trans
      (Nat.le_add_left _ _)
  apply Nat.add_le_add
  · apply allCharges_le
    · exact fun i => ⟨(costed s c i).1,(costed s c i).2.1.trans h⟩
    · exact fun i => ⟨(costed s c (i/4)).1,((costed s c (i/4)).2.2 (col i)).trans h⟩
  · simpa only [card_range,nsmul_eq_mul] using sum_le_card_nsmul (range N)
      (fun j => runtime s c j) B (fun j _ => (costed s c j).1)

section Uniform
variable {t c : Word → ℕ}

private theorem mul_bound {f g : Word → ℕ} (hf : Bounded f) (hg : Bounded g) :
    Bounded (fun x => f x * g x) := by
  obtain ⟨C,d,hf⟩ := hf
  obtain ⟨K,e,hg⟩ := hg
  refine ⟨C*K,d+e,fun x => ?_⟩
  rw [pow_add]
  exact (Nat.mul_le_mul (hf x) (hg x)).trans_eq (by ring)

private theorem const_bound (n : ℕ) : Bounded (fun _ => n) :=
  ⟨n,0,fun _ => by simp⟩

theorem budget_poly (ht : Bounded (fun x => 2^(t x))) (hc : Bounded c) :
    Bounded (fun x => localBudget (t x) (c x)) := by
  have hg : Bounded t := by
    obtain ⟨C,D,h⟩ := ht
    exact ⟨C,D,fun x => (Nat.lt_two_pow_self (n:=t x)).le.trans (h x)⟩
  have hh := hg.add (const_bound 2)
  have hr : Bounded (fun x => readCost (2^t x) (c x)) :=
    hc.add (((ht.scale 4).add (const_bound 1)).scale 32)
  unfold localBudget
  simp only [sq]
  exact (mul_bound ((const_bound 2).add (ht.scale 17)) hr).add
    ((mul_bound hh hh).scale (budgetCoeff plans))

/-- The constants do not depend on the record stream or the alphabets.
The only resource assumptions are the tape count and the unit price of
reading and comparing typed data. -/
theorem total_poly (ht : Bounded (fun x => 2^(t x))) (hc : Bounded c) :
    ∃ C D : ℕ, ∀ (x : Word) (R V : Type) [DecidableEq R] [DecidableEq V]
      (s : Bits (t x) → TapeRecord R V), total s (c x) ≤ C*(x.length+1)^D := by
  have hn : Bounded (fun x => 2^(t x + 8)) := by
    simp only [pow_add,mul_comm _ (2^8)]
    exact ht.scale (2^8)
  have hb := budget_poly ht hc
  have ha := mul_bound (hn.scale 5)
    (mul_bound ((hn.scale 4).add (const_bound 1))
      (((hb.scale 3).add (hn.scale 8)).add (const_bound 2)))
  obtain ⟨C,D,h⟩ := ha.add (mul_bound hn hb)
  exact ⟨C,D,fun x _ _ _ _ s => (total_bound s (c x)).trans (h x)⟩

end Uniform
end PZK.TapeRecord
