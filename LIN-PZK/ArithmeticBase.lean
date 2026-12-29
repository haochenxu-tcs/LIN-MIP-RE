import ArithmeticScan

/-! Canonical binary words, arithmetic, and unary counters. -/
noncomputable section
namespace Bridge
open Fast
open PZK.Binary (val val_bits)
set_option maxHeartbeats 600000
set_option Elab.async false

variable {e : Env} {f g : e.X → Word} {a b : e.X → ℕ}

namespace W

theorem value (h : W e f) : N e (fun x => val (f x)) :=
  (h.rev.scan (.const []) false Bits.stripStep).rev.congr fun _ => by
    rw [Bits.strip_scan,Bits.strip]

theorem binary (h : W e f) : N e (fun x => (BitVec.ofBoolListLE (f x)).toNat) :=
  h.value.congr fun _ => by simp only [Bits.ofBoolList]

theorem unaryLen (h : W e f) : U e (fun x => (f x).length) :=
  (h.scan (.const []) () Bits.lenStep).congr fun _ => Bits.len_scan _

theorem skip (h : W e f) (k : U e a) : W e (fun x => (f x).drop (a x)) :=
  (h.scan k () Bits.skipStep).congr fun _ => Bits.skip_scan _ _

theorem firstBit (h : W e f) : B e (fun x => (f x).headD false) :=
  (h.scan (.const [false]) false Bits.headStep).congr fun _ => Bits.head_scan _

theorem switch {p : e.X → Prop} [∀ x, Decidable (p x)] (h : B e (fun x => decide (p x)))
    (ht : W e f) (hf : W e g) : W e (fun x => if p x then f x else g x) :=
  W.split (p := p) h ((ht.cut p).congr fun y => (if_pos y.2).symm)
    ((hf.cut (fun x => ¬p x)).congr fun y => (if_neg y.2).symm)

theorem chooseBit {c : e.X → Bool} (h : B e c) (ht : W e f) (hf : W e g) :
    W e (fun x => if c x then f x else g x) :=
  W.switch (p := fun x => c x = true) (h.congr fun _ => by simp) ht hf

end W

theorem Space.of_bound {n d : e.X → ℕ} {v : e.X → ℕ → Word}
    (b : Small e d) (h : ∀ x i, i ≤ n x → (v x i).length ≤ d x) :
    Space e n v := by
  obtain ⟨a,c,hb⟩ := b
  exact ⟨a,c,fun x i hi => (h x i hi).trans (hb x)⟩

namespace N

theorem const (m : ℕ) : N e (fun _ => m) := W.const m.bits

theorem smallBits (h : N e a) : Small e (fun x => (a x).size) :=
  h.small.below fun _ => (Nat.size_eq_bits_len _).ge

theorem add (h : N e a) (k : N e b) : N e (fun x => a x + b x) :=
  ((h.append (.const [false])).scan (k.append (.const [false])) false Bits.sumStep).value.congr
    fun _ => by simp only [Bits.plus,val_bits,val_bits]

theorem lt (h : N e a) (k : N e b) : B e (fun x => decide (a x < b x)) :=
  ((W.const [false]).append (h.scan k false Bits.cmpStep)).rev.firstBit.congr fun _ => by
    simp only [List.cons_append,List.nil_append,Bits.cmp,val_bits]

theorem sub (h : N e a) (k : N e b) : N e (fun x => a x - b x) := by
  refine W.split (p := fun x => a x < b x) (h.lt k) ?_ ?_
  · exact (N.const 0).congr fun x => by simp only [Nat.sub_eq_zero_of_le x.2.le]
  · have t := (h.scan k false Bits.diffStep).value
    refine (t.cut (fun x => ¬a x < b x)).congr ?_
    intro x
    simp only [Bits.diff_val (a x.1).bits (b x.1).bits (by simpa only [val_bits] using le_of_not_gt x.2),val_bits,val_bits]

theorem eq (h : N e a) (k : N e b) : B e (fun x => decide (a x = b x)) := by
  have z := W.const (e := e) [false]
  have o := W.const (e := e) [true]
  refine (W.switch (p := fun x => a x < b x) (h.lt k) z
    (W.switch (p := fun x => b x < a x) (k.lt h) z o)).congr ?_
  intro x
  split_ifs <;> simp <;> omega

end N

namespace U

theorem bound (h : U e a) : Small e a :=
  h.small.below fun _ => (unary_length _).ge

theorem bin (h : U e a) : N e a := by
  let v : e.X → ℕ → Word := fun _ i => i.bits
  have hb : Space e a v := Space.of_bound h.bound fun _ i hi =>
    (Nat.size_eq_bits_len i).le.trans ((Nat.size_le.mpr Nat.lt_two_pow_self).trans hi)
  refine W.loop a v h (.const _) hb ?_
  have ha : N (cycle e a v) (fun y => y.2.val) := W.acc e a v hb
  exact ha.add (.const 1)

end U

theorem N.clog2 (h : N e a) : N e (fun x => Nat.clog 2 (a x)) := by
  refine (h.sub (.const 1)).unaryLen.bin.congr ?_
  intro x
  simp only [Nat.size_eq_bits_len]
  congr 1
  apply le_antisymm
  · apply Nat.size_le.mpr
    have := Nat.le_pow_clog (by decide : 1 < 2) (a x)
    have : 0 < 2 ^ Nat.clog 2 (a x) := by positivity
    omega
  · apply (Nat.le_pow_iff_clog_le (by decide : 1 < 2)).mp
    have := Nat.lt_size_self (a x - 1)
    omega

end Bridge
