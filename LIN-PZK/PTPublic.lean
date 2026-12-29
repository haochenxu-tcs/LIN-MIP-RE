import PTLast
import PTConvert

/-!
# Public protocol on integer names

The input tape is split into the integer carried by the first base+8 bits
and one of four choices carried by the two remaining bits. The selected
port is retained privately. The two public questions and the private index
are computed together. Grading uses a reply of the prescribed width.
-/

noncomputable section
namespace Fast
open LinearTest Game Parity PZK PZK.Compiled
open PZK.LastMile
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000
set_option Elab.async false
set_option genSizeOf false
attribute [local irreducible] Compiled.Program.base Compiled.Program.row
local instance publicToken : Fintype PZK.Input.template.Token := PZK.Input.template.finite_token

def access (V : Compiled.Program) (w : Word) := LastMile.source (V.row w)

namespace Physical

/-- This output contains both messages and the private retained index. -/
def request (V : Compiled.Program) (w : Word) (j : ℕ) (i : Fin 4) : (ℕ × ℕ) × ℕ :=
  let s := V.row w
  (TapeRecord.ask s j i,
    if (TapeRecord.execute s (TapeRecord.draw s j)).single then 0 else i.val)

/-- All publicly computable row fields, with unused ports padded. -/
def data (V : Compiled.Program) (w : Word) (r : ℕ) : Bool × Bool × (Fin 4 → ℕ) :=
  let s := V.row w
  let a := TapeRecord.execute s r
  (a.single, a.rhs, fun i => TapeRecord.port s r i.val)

theorem request_ask (V : Compiled.Program) (w : Word)
    (t : Bits (V.aliceBits w)) (i : Fin 4) :
    (request V w (Flat.bitsEquiv _ t).val i).1 = V.ask w t i := by
  simp only [request,Compiled.Program.ask]

theorem request_sample (V : Compiled.Program) (w : Word)
    (t : Bits (V.randomness w)) :
    let z := Compiled.Program.Round.toss (V.base w) t
    request V w (Flat.bitsEquiv _ z.1).val z.2 =
      ((V.sample w t).sent, (V.sample w t).i.val) := by
  intro z
  rw [request,Compiled.Program.sample,Compiled.Program.Round.sample,
    Compiled.Program.Round.start,Compiled.Program.index_eq]
  simp only [z,TapeRecord.ask,Compiled.Program.choosePort]

end Physical

/-- Every operation has a fixed first-order derivation. These statements
    allow arbitrary computed parameters, including nested loop indices.
    The method for getting the random tape length has no random input. -/
structure PublicPT (V : Compiled.Program) : Prop where
  coins : ∀ e : Env, PT e (fun x => V.randomness (e.word x))
  ask : ∀ {e : Env} {j : e.X → ℕ} {i : e.X → Fin 4}, PT e j → PT e i →
    PT e (fun x => Physical.request V (e.word x) (j x) (i x))
  row : ∀ {e : Env} {r : e.X → ℕ}, PT e r → PT e (fun x => Physical.data V (e.word x) (r x))
  grade : ∀ {e : Env} {r : e.X → ℕ} {i : e.X → Fin 4}
    {k : Fin 5} {a : e.X → Fin k.val → Bool} {b : e.X → Bool},
    PT e r → PT e i → PT e a → PT e b →
    PT e (fun x => V.grade (e.word x) (r x) (i x).val (List.ofFn (a x)) (b x))
  simulate : ∀ {e : Env} {r u : e.X → ℕ} {c : e.X → Simulation.Coins},
    PT e r → PT e u → PT e c →
    PT e (fun x => V.simulate (e.word x) (r x) (u x) (c x))

private theorem getBit (b : Bool) : decide (b.toNat = 1) = b := by cases b <;> rfl

theorem publicPT (V : Compiled.Program) (h : Ready (access V))
    (hb : ∀ e : Env, PT e (fun x => V.base (e.word x))) : PublicPT V := by
  constructor
  · intro e
    exact (hb e).add (.const 10)
  · intro e j i hj hi
    exact (h.samplePT hj hi).congr (fun x =>
      sample_correct (V.row (e.word x)) (j x) (i x))
  · intro e r hr
    let s := fun x => V.row (e.word x)
    have hs : PT e (fun x => (TapeRecord.execute (s x) (r x)).single) := by
      apply ((h.compile arCode hr (.const 0)).eq (.const 1)).congr
      intro x
      rw [arCode,access,Term.eval_isSingle,Term.eval_a,getBit]
    have ht : PT e (fun x => (TapeRecord.execute (s x) (r x)).rhs) := by
      apply ((h.compile rhsCode hr (.const 0)).eq (.const 1)).congr
      intro x
      rw [rhsCode,access,Term.eval_parityBit,Term.eval_a,getBit]
    have hu : PT e (fun x (i : Fin 4) => TapeRecord.port (s x) (r x) i.val) := by
      apply PT.tuple
      intro i
      apply (h.compile (Term.publicPort .a .b) hr (.const i.val)).congr
      intro x
      rw [access,Term.eval_publicPort,Term.eval_a,Term.eval_b]
    exact hs.pair (ht.pair hu)
  · intro e r i k a b hr hi ha hb'
    simp only [Compiled.Program.grade]
    exact (h.gradePT hr hi (k:=k) ha hb').congr (fun x =>
      check_correct (V.row (e.word x)) (r x) (i x) (k:=k) (a x) (b x))
  · intro e r u c hr hu hc
    simp only [Compiled.Program.simulate]
    exact (h.simulatePT hr hu hc).congr (fun x =>
      simulator_correct (V.row (e.word x)) (r x) (u x) (c x))

end Fast

namespace Fast
open LinearTest PZK
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 650000
local instance fieldToken : Fintype PZK.Input.template.Token := PZK.Input.template.finite_token

/-- The same hypotheses also certify all seven fields of the ordinary,
    pre-transformation game. The witness here is a first-order program
    derivation, separate from the PolyStack access proposition. -/
theorem sourceFieldsPT (V : Compiled.Program) (h : Ready (access V))
    (hb : ∀ e : Env, PT e (fun x => V.base (e.word x))) :
    FieldsPT V.source.family := by
  have he : (fun w => LastMile.source (V.params.emitted V.code w)) = access V := by
    funext w
    rw [access,V.row_eq]
  rw [← he] at h
  exact FieldsPT.of_models (V.params.tables V.code) h hb

end Fast


namespace Fast.Native
open LinearTest PZK
open scoped Classical
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 4096
local instance accessToken : Fintype PZK.Input.template.Token := PZK.Input.template.finite_token
attribute [local irreducible] Hon.System.time Hon.System.span Hon.Generate.concrete
  Hon.Generate.directionMap

variable {V : PZK.Compiled.Program} (h : Native V)
include h

theorem ready : Fast.Ready (access V) where
  bounded := V.count_bound
  count := fun {e} => sourceN h e
  single := fun {e} {_} hj => sourceSingle h e hj
  rhs := fun {e} {_} hj => sourceRhs h e hj
  sameRow := fun {e} {_ _} hi hj => sourceSameRow h e hi hj
  samePort := fun {e} {_ _} hi hj => sourceSamePort h e hi hj

theorem verifier : PublicPT V := publicPT V (ready h) (base h)

theorem fields : FieldsPT V.source.family := sourceFieldsPT V (ready h) (base h)

end Fast.Native

namespace Fast
open LinearTest Game Parity PZK PZK.Compiled
open scoped Classical
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 4096
set_option Elab.async false
set_option genSizeOf false
attribute [local irreducible] Compiled.Program.base Compiled.Program.row
local instance sampledToken : Fintype PZK.Input.template.Token := PZK.Input.template.finite_token

namespace Physical

private theorem packed (n r : ℕ) :
    (Flat.bitsEquiv n (TapeRecord.coins n r)).val = r % 2 ^ n := by
  let q : Fin (2 ^ n) := ⟨r % 2 ^ n,Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
  suffices Flat.bitsEquiv n (TapeRecord.coins n r) = q by rw [this]
  apply (Flat.bitsEquiv n).symm.injective
  rw [Equiv.symm_apply_apply]
  funext i
  change r.testBit i.val = (r % 2^n).testBit i.val
  simp [Nat.testBit_mod_two_pow,i.isLt]

def lastPair (p : Bool × Bool) : Fin 4 := TestResample.index 2 (Convert.pair.symm p)

theorem request_packed (V : Compiled.Program) (w : Word) (a : ℕ) :
    let q := V.sample w (TapeRecord.coins _ a)
    request V w (a % 2^V.aliceBits w)
      (lastPair (a.testBit (V.aliceBits w), a.testBit (V.aliceBits w+1))) =
        (q.sent, q.i.val) := by
  refine Eq.trans ?_ (request_sample V w (TapeRecord.coins _ a))
  refine congrArg₂ (request V w) (packed (V.aliceBits w) a).symm ?_
  · let z := (Convert.split (V.aliceBits w) 2 (TapeRecord.coins _ a)).2
    change TestResample.index 2 (Convert.pair.symm (Convert.pair z)) = TestResample.index 2 z
    rw [Equiv.symm_apply_apply]

/-- The only external argument besides the word is a single random tape. -/
def sampleEnv (V : Compiled.Program) : Env where
  X := Σ w : Word, Bits (V.randomness w)
  word y := y.1
  input := fun f => SameArg f (fun y : Σ w : Word, Bits (V.randomness w) => List.ofFn y.2)

structure SimArgs (aliceBits bobBits : Word → ℕ) where
  w : Word
  r : Fin (2^aliceBits w)
  u : Fin (2^bobBits w)
  z : Simulation.Coins

abbrev SimInput (V : Compiled.Program) := SimArgs V.aliceBits V.bobBits

/-- Only the word, two binary names and three independent bits are supplied. -/
def simEnv (V : Compiled.Program) : Env where
  X := SimInput V
  word y := y.w
  input := fun f => SameArg f (fun y : SimInput V => y.r.val) ∨
    SameArg f (fun y : SimInput V => y.u.val) ∨ SameArg f (fun y : SimInput V => y.z)

private theorem unpacked {n : ℕ} (t : Bits n) :
    TapeRecord.coins n (BitVec.ofBoolListLE (List.ofFn t)).toNat = t := by
  funext i
  change (BitVec.ofBoolListLE (List.ofFn t)).toNat.testBit i.val = t i
  rw [BitVec.testBit_toNat,BitVec.getLsb_ofBoolListLE]
  simp [List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.isLt]

end Physical


namespace PublicPT
open Physical

variable {V : Compiled.Program} (h : PublicPT V)
include h

theorem packed_sample {e : Env} {a : e.X → ℕ} (ha : PT e a) :
    PT e (fun x =>
      let q := V.sample (e.word x) (TapeRecord.coins _ (a x))
      (q.sent, q.i.val)) := by
  have hw : PT e (fun x => V.aliceBits (e.word x)) := by
    apply ((h.coins e).sub (.const 2)).congr
    intro x
    simp [Compiled.Program.aliceBits, Compiled.Program.randomness]
  have hb : Small e (fun x => V.aliceBits (e.word x)) := by
    have hN := Small.of_word (e:=e) V.count_bound
    exact (hN.add (.const 8)).below (fun x =>
      Nat.add_le_add_right (Nat.lt_two_pow_self (n:=V.base (e.word x))).le _)
  have hj := ha.mod ((PT.const 2).pow hw hb)
  have hi := ((ha.testBit hw).pair (ha.testBit (hw.add (.const 1)))).table lastPair
  exact (h.ask hj hi).congr (fun x => request_packed V (e.word x) (a x))

theorem sample :
    PT (sampleEnv V) (fun x =>
      let q := V.sample x.1 x.2
      (q.sent, q.i.val)) := by
  have ht : PT (sampleEnv V) (fun x => List.ofFn x.2) := .arg SameArg.rfl
  apply (h.packed_sample ht.binary).congr
  intro x
  rw [unpacked]
  rfl

theorem simulator :
    PT (simEnv V) (fun x => V.simulate x.w x.r.val x.u.val x.z) := by
  have hr : PT (simEnv V) (fun y => y.r.val) := .arg (Or.inl SameArg.rfl)
  have hu : PT (simEnv V) (fun y => y.u.val) := .arg (Or.inr (Or.inl SameArg.rfl))
  have hz : PT (simEnv V) (fun y => y.z) := .arg (Or.inr (Or.inr SameArg.rfl))
  exact h.simulate hr hu hz

end PublicPT
end Fast

namespace Fast.Physical
open LinearTest Game Parity PZK PZK.Compiled
open scoped Classical
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 4096
set_option Elab.async false
set_option genSizeOf false
attribute [local irreducible] Compiled.Program.base Compiled.Program.row
local instance timedToken : Fintype PZK.Input.template.Token := PZK.Input.template.finite_token

/-- A numerical cost estimate for the nine fixed last-stage expressions.
    Each instruction may call two input-record readers. The allowance
    per reader can be any polynomial bound, for example V.unitCost. -/
theorem program_ticks (V : Compiled.Program) {cost : Word → ℕ}
    (hc : Binary.Bounded cost) :
    ∃ C D : ℕ, ∀ w : Word, ∀ j i : ℕ, j < 2^V.bobBits w → i < 2^V.bobBits w →
      ∀ k, ((LastMile.programs k).run (access V w) j i).2 * (2 * cost w + 1)
        ≤ C * (w.length + 1)^D := by
  obtain ⟨m,d,hm⟩ := V.count_bound
  obtain ⟨b,e,he⟩ := hc
  let n := fun t : ℕ => 1024 * (m * (t+1)^d)
  have hn : LastMile.Small n := ⟨1024*m,d,fun _ => by simp [n,Nat.mul_assoc]⟩
  obtain ⟨p,hp,g⟩ := LastMile.program_bounds n hn
  have hu : LastMile.Small (fun t => b * (t+1)^e) := ⟨b,e,fun _ => le_rfl⟩
  obtain ⟨C,D,h⟩ := hp.mul (((LastMile.Small.lit 2).mul hu).add (.lit 1))
  refine ⟨C,D,fun w j i hj hi k => ?_⟩
  have hw : 2^V.bobBits w ≤ n w.length := by
    rw [Compiled.Program.bobBits,pow_add,Nat.mul_comm]
    exact Nat.mul_le_mul_left 1024 (hm w)
  have ha : (access V w).N ≤ n w.length :=
    (hm w).trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 1024))
  exact (Nat.mul_le_mul
    (g w.length _ _ _ ha (hj.le.trans hw) (hi.le.trans hw) k)
    (Nat.succ_le_succ (Nat.mul_le_mul_left 2 (he w)))).trans (h _)

end Fast.Physical


namespace Fast
open LinearTest Game Parity PZK PZK.Compiled
open scoped Classical
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 4096
set_option Elab.async false
set_option genSizeOf false
attribute [local irreducible] Compiled.Program.base Compiled.Program.row

namespace Physical

def wordEnv : Env where
  X := Word
  word := id
  input := fun _ => False

abbrev Reply := Σ k : Fin 5, Fin k.val → Bool

structure GradeArgs (aliceBits : Word → ℕ) where
  w : Word
  r : Fin (2^aliceBits w)
  i : Fin 4
  a : Reply
  b : Bool

abbrev GradeInput (V : Compiled.Program) := GradeArgs V.aliceBits

def gradeEnv (V : Compiled.Program) : Env where
  X := GradeInput V
  word y := y.w
  input := fun f => SameArg f (fun y : GradeInput V => y.r.val) ∨
    SameArg f (fun y : GradeInput V => y.i) ∨ SameArg f (fun y : GradeInput V => y.a) ∨
      SameArg f (fun y : GradeInput V => y.b)

end Physical

namespace PublicPT
open Physical
variable {V : Compiled.Program} (h : PublicPT V)
include h

theorem tape_length : PT wordEnv V.randomness := h.coins wordEnv

/-- One grader for all reply lengths, with the retained index supplied
    privately and no random input. -/
theorem grader :
    PT (gradeEnv V) (fun x => V.grade x.w x.r.val x.i.val (List.ofFn x.a.2) x.b) := by
  have hr : PT (gradeEnv V) (fun y => y.r.val) := .arg (Or.inl SameArg.rfl)
  have hi : PT (gradeEnv V) (fun y => y.i) := .arg (Or.inr (Or.inl SameArg.rfl))
  have ha : PT (gradeEnv V) (fun y => y.a) := .arg (Or.inr (Or.inr (Or.inl SameArg.rfl)))
  have hb : PT (gradeEnv V) (fun y => y.b) := .arg (Or.inr (Or.inr (Or.inr SameArg.rfl)))
  refine ha.casesOnKey ?_
  intro a
  let p := fun y : GradeInput V => y.a = a
  apply (h.grade (k:=a.1) (hr.cut p) (hi.cut p) (.const a.2) (hb.cut p)).congr
  intro y
  change V.grade y.val.w y.val.r.val y.val.i.val (List.ofFn a.2) y.val.b = _
  exact congrArg (fun c : Reply => V.grade y.val.w y.val.r.val y.val.i.val
    (List.ofFn c.2) y.val.b) (show y.val.a = a from y.property).symm

end PublicPT
end Fast

