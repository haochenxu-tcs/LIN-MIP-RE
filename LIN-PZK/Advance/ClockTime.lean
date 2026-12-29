import Advance.ClockBinary
import Advance.ClockFamily

/-! Binary fair-coin source, message output and final acceptance pass.
A trial reads one block of 39 fresh bits per code digit and one further
fixed block at the beginning. All reformatting uses finite tables. -/
noncomputable section
set_option synthInstance.maxSize 12288
set_option maxHeartbeats 1500000
namespace LinearTest.Time.Clock
open Parity Encode Finset
open scoped Classical BigOperators

variable {m t k s b L : ℕ} {I : Type}

abbrev PacketIn (t k s b : ℕ) := Bool × Bits 39 × Option (Bits (extra t k s b))

def sourceTape (d : Digits m) (z : Bits (count m t k s b)) : Bus (PacketIn t k s b) m :=
  let a := Draw.divide (extra t k s b) (m*39) z
  fun j => (d j,fun i => a.2 (finProdFinEquiv (j,i)),
    if j.val = 0 then some a.1 else none)

def receiveBit (t k s b : ℕ) : Program (PacketIn t k s b) (Input t k s b) :=
  .table fun a => (a.1,digitCode a.2.1,(a.2.2.map (ctlCode t k s b)).getD default)

theorem receive_ok (d : Digits m) (z : Bits (count m t k s b)) :
    (receiveBit t k s b).eval m (sourceTape d z) = start d (random m t k s b z) := by
  funext i
  simp only [sourceTape,receiveBit,Program.eval,start]
  split <;> rfl

variable (p : ℕ) [Fact p.Prime] (q : Device p t k L b I)

def deliver : Program (PacketIn t k (slots p) b) (OutCol p t k L b I) :=
  letI := (alphabets q).2
  ((receiveBit _ _ _ _).seq q).seq (.table id)

def communicate (d : Digits m) (z : Bits (count m t k (slots p) b)) :=
  (deliver p q).execute m (sourceTape d z)

theorem communicate_eq (d : Digits m) (z : Bits (count m t k (slots p) b)) :
    Program.contents (communicate p q d z).1 = transcript p q d (random m t k (slots p) b z) := by
  simp only [communicate,transcript,Program.execute_spec,Program.buffer_eq,deliver,
    Program.eval,receive_ok]
  rfl

def evaluate (hm : 0 < m) (d : Digits m) (P : Players p m t k L b I) : ℝ :=
  𝔼 z, round hm P (Program.contents (communicate p q d z).1)

theorem evaluate_eq (hm : 0 < m) (d : Digits m) :
    evaluate p q hm d = outcome p q hm d := by
  funext S
  apply Fintype.expect_equiv (random m t k (slots p) b)
  intro z
  rw [communicate_eq]

def checkReply (hm : 0 < m) (d : Digits m) (z : Bits (count m t k (slots p) b))
    (a : Digits 4) (c : Bool) : Bool × ℕ :=
  let u := communicate p q d z
  let r := (Program.contents u.1 ⟨0,hm⟩).2.2
  let v := gradeTable.execute 1 (fun _ => (r,a,c))
  (Program.contents v.1 0,count m t k (slots p) b + u.2 + v.2)

def budget (n : ℕ) :=
  count n t k (slots p) b + (deliver p q).coeff * (n+1)^(deliver p q).degree + 4

theorem checkReply_ok (hm : 0 < m) (d : Digits m) (z : Bits (count m t k (slots p) b))
    (a : Digits 4) (c : Bool) {n : ℕ} (hn : m ≤ n) :
    (checkReply p q hm d z a c).1 =
      accepts ((Program.contents (communicate p q d z).1 ⟨0,hm⟩).2.2) a c ∧
    (checkReply p q hm d z a c).2 ≤ budget p q n := by
  let u := communicate p q d z
  have h := gradeTable_run ((Program.contents u.1 ⟨0,hm⟩).2.2) a c
  refine ⟨h.1,?_⟩
  have hu : u.2 ≤ (deliver p q).coeff * (n+1)^(deliver p q).degree := by
    simp only [u,communicate,Program.execute_spec]
    exact ((deliver p q).polynomial m).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (Nat.succ_le_succ hn) _))
  exact Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right 39 hn) _) hu) h.2.le

theorem number_pr : Primrec number := by
  refine (Primrec.cond (Primrec.beq.comp .id (Primrec.const 0)) (Primrec.const [false])
    (Primrec.list_concat.comp Reduction.unpackWord_pr (Primrec.const true))).of_eq ?_
  intro n
  by_cases h : n = 0
  · subst n; rfl
  · have h0 : (n == 0) = false := by simp [h]
    simp [number,h,h0]

theorem digits_list (i : ℕ) : List.ofFn (Structural.digits i) = number i := by
  have aux {n : ℕ} (w : List Bool) (h : w.length = n) :
      List.ofFn (h ▸ Time.unpack w : Digits n) = w := by
    subst n
    simp [Time.unpack]
  exact aux _ (number_length i)

theorem table_pr (e : List Bool → ℕ) (he : Primrec e) {Z : Type} [Primcodable Z]
    (u : OutCol p t k L b I → Z) :
    Primrec₂ (fun x : List Bool => fun r : ℕ =>
      List.ofFn (fun i => u (Program.contents (communicate p q (Structural.digits (e x))
          (fun j => Flat.bits r j.val)).1 i))) := by
  refine Primrec₂.mk (((transcript_pr p q u).comp ((number_pr.comp he).comp Primrec.fst)
    Primrec.snd).of_eq ?_)
  intro a
  have aux (n : ℕ) (d : Digits n) (r : ℕ) :
      List.ofFn (fun i => u (transcript p q (Time.unpack (List.ofFn d))
        (random (List.ofFn d).length t k (slots p) b (fun i => Flat.bits r i.val)) i)) =
        List.ofFn (fun i => u (transcript p q d
          (random n t k (slots p) b (fun i => Flat.bits r i.val)) i)) := by
    generalize hw : List.ofFn d = w
    have hn : n = w.length := by rw [← hw,List.length_ofFn]
    subst n
    have hd : d = Time.unpack w := by
      funext i
      have h := congrArg (fun l => l[i.val]?) hw
      simpa [Time.unpack,List.getElem?_eq_getElem i.isLt] using h
    rw [hd]
  simp only [communicate_eq]
  let R := fun w : List Bool => List.ofFn (fun i => u (transcript p q (Time.unpack w)
    (random w.length t k (slots p) b (fun i => Flat.bits a.2 i.val)) i))
  exact (congrArg R (digits_list (e a.1)).symm).trans (aux _ (Structural.digits (e a.1)) a.2)

end LinearTest.Time.Clock
