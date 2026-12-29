import LinearTest.Reduction
import LinearTest.BitTable

/-!
# Hardwiring finite words into halting instances (P §6)

The generic representation of lists is convenient for computability.
For a storage bound we instead keep the low digits of the input in order
and add one high marker bit. A fixed code fragment per digit constructs
this number inside a program. Size bounds are for the actual syntax tree
and binary data, with no time bound on Mathlib's Gödel numbering.
-/

namespace LinearTest.Reduction
open Nat.Partrec

theorem word_recognizer {L : List Bool → Prop} (h : REPred L) :
    ∃ c : Code, ∀ x, L x ↔ (c.eval (Encodable.encode x)).Dom := by
  unfold REPred Partrec at h
  obtain ⟨c, hc⟩ := Code.exists_code.mp h
  refine ⟨c, fun x => ?_⟩
  simp [hc]
  exact ⟨fun hx => ⟨hx, trivial⟩, fun hx => hx.1⟩

private theorem prefix_constant {d : Code} {p : Prop}
    (he : ∀ j, (d.eval j).Dom ↔ p) (m : ℕ) : PrefixHalts d m ↔ p :=
  ⟨fun ht => (he 0).mp (ht 0 (Nat.zero_le _)), fun hs j _ => (he j).mpr hs⟩

/-- The standard input encoding suffices for existence and computability. -/
theorem generic_hardwire {L : List Bool → Prop} (h : REPred L) :
    ∃ c : Code, (∀ x, L x ↔ (c.eval (Encodable.encode x)).Dom) ∧
      Primrec (fun x : List Bool => c.comp (Code.const (Encodable.encode x))) ∧
      ∀ x m, PrefixHalts (c.comp (Code.const (Encodable.encode x))) m ↔ L x := by
  obtain ⟨c, hc⟩ := word_recognizer h
  refine ⟨c, hc, Code.comp_prim.comp (Primrec.const _) (Code.const_prim.comp Primrec.encode),
    fun x => prefix_constant (fun j => ?_)⟩
  rw [Code.eval]
  dsimp only
  rw [Code.eval_const, Part.bind_eq_bind, Part.bind_some]
  exact (hc x).symm

/-- Little-endian input digits followed by a high 1, even for the empty input. -/
def payload (x : List Bool) : ℕ := x.foldr Nat.bit 1

@[simp] theorem payload_nil : payload [] = 1 := rfl

@[simp] theorem payload_cons (b : Bool) (x : List Bool) :
    payload (b :: x) = Nat.bit b (payload x) := rfl

theorem payload_bounds (x : List Bool) :
    2 ^ x.length ≤ payload x ∧ payload x < 2 ^ (x.length + 1) := by
  induction x with
  | nil => decide
  | cons b x ih =>
    rw [payload_cons, Nat.bit_val, List.length_cons, pow_succ' 2 (x.length + 1),
      pow_succ' 2 x.length]
    cases b <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega

theorem payload_pos (x : List Bool) : 0 < payload x :=
  (Nat.two_pow_pos _).trans_le (payload_bounds x).1

@[simp] theorem payload_log2 (x : List Bool) : (payload x).log2 = x.length := by
  have hp := (payload_pos x).ne'
  exact le_antisymm (Nat.le_of_lt_succ ((Nat.log2_lt hp).mpr (payload_bounds x).2))
    ((Nat.le_log2 hp).mpr (payload_bounds x).1)

theorem payload_marker (x : List Bool) : (payload x).testBit x.length = true := by
  induction x with
  | nil => rfl
  | cons b x ih => rw [payload_cons, List.length_cons, Nat.testBit_bit_succ, ih]

theorem payload_digit (x : List Bool) (i : ℕ) (hi : i < x.length) :
    (payload x).testBit i = x[i] := by
  induction x generalizing i with
  | nil => simp at hi
  | cons b x ih =>
    cases i with
    | zero => exact Nat.testBit_bit_zero b (payload x)
    | succ i => rw [payload_cons, Nat.testBit_bit_succ, List.getElem_cons_succ, ih]

open Primrec in
theorem payload_pr : Primrec payload := by
  have hto : Primrec Bool.toNat := by
    refine (Primrec.cond .id (const 1) (const 0)).of_eq ?_
    intro b
    cases b <;> rfl
  have hbit : Primrec₂ Nat.bit := by
    refine Primrec₂.mk ((nat_add.comp (nat_mul.comp (const 2) snd) (hto.comp fst)).of_eq ?_)
    exact fun p => (Nat.bit_val _ _).symm
  exact list_foldr (h := fun _ p => Nat.bit p.1 p.2) .id (const 1)
    (Primrec₂.mk (hbit.comp (fst.comp snd) (snd.comp snd)))

open Primrec in
theorem log2_pr : Primrec Nat.log2 := by
  have hp : PrimrecRel (fun n i : ℕ => 2 ^ i ≤ n) :=
    nat_le.comp (Flat.powTwo_pr.comp snd) fst
  refine (nat_findGreatest .id hp).of_eq fun n => ?_
  by_cases hn : n = 0
  · subst n
    rw [Nat.log2]
    simp
  · have hh := Nat.log2_self_le hn
    exact le_antisymm ((Nat.le_log2 hn).mpr (Nat.findGreatest_spec
      (P := fun i => 2 ^ i ≤ n) (Nat.log2_le_self n) hh))
      (Nat.le_findGreatest (Nat.log2_le_self n) hh)

/-- Read all digits below the highest nonzero bit. -/
def unpackWord (n : ℕ) : List Bool :=
  List.ofFn fun i : Fin n.log2 => Flat.bits n i.val

theorem unpackWord_pr : Primrec unpackWord := Flat.bitsList_pr.comp .id log2_pr

@[simp] theorem unpack_payload (x : List Bool) : unpackWord (payload x) = x := by
  apply List.ext_getElem
  · simp [unpackWord]
  · intro i h₁ h₂
    simpa only [unpackWord, List.getElem_ofFn, Flat.bits] using payload_digit x i h₂

theorem payload_injective : Function.Injective payload :=
  Function.LeftInverse.injective unpack_payload

/-- One fixed program recognizes the language on the short representation. -/
theorem binary_program {L : List Bool → Prop} (h : REPred L) :
    ∃ c : Code, ∀ x, L x ↔ (c.eval (payload x)).Dom := by
  unfold REPred at h
  have h' := (h.comp unpackWord_pr.to_comp).map (Computable.const (0 : ℕ)).to₂
  obtain ⟨c, hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp h')
  refine ⟨c, fun x => ?_⟩
  rw [hc]
  change L x ↔ ∃ _ : L (unpackWord (payload x)), True
  simp

/- A concrete binary literal compiler. On input (a,n), the addition
template starts at a and takes n successors. -/
private def addCode : Code := .prec .id (.comp .succ (.comp .right .right))

private theorem eval_addCode (a n : ℕ) : addCode.eval (Nat.pair a n) = Part.some (a + n) := by
  unfold addCode
  induction n with
  | zero => rw [Code.eval_prec_zero, Code.eval_id, Nat.add_zero]
  | succ n ih =>
    rw [Code.eval_prec_succ, ih, Part.bind_eq_bind, Part.bind_some]
    simp only [Code.eval, Part.bind_eq_bind, Part.bind_some, Nat.unpair_pair, PFun.coe_val,
      Nat.add_succ]

private def twiceCode : Code := .comp addCode (.pair .id .id)

private theorem eval_twiceCode (n : ℕ) : twiceCode.eval n = Part.some (2 * n) := by
  unfold twiceCode
  rw [Code.eval]
  dsimp only
  have h : (Code.pair .id .id).eval n = Part.some (Nat.pair n n) := by
    rw [Code.eval]
    simp [Seq.seq]
  rw [h, Part.bind_eq_bind, Part.bind_some, eval_addCode, two_mul]

private def digitCode (b : Bool) : Code :=
  bif b then Code.comp Code.succ twiceCode else twiceCode

private theorem eval_digitCode (b : Bool) (n : ℕ) :
    (digitCode b).eval n = Part.some (Nat.bit b n) := by
  rw [Nat.bit_val]
  cases b with
  | false => exact eval_twiceCode n
  | true =>
    change (Code.comp Code.succ twiceCode).eval n = _
    rw [Code.eval]
    dsimp only
    rw [eval_twiceCode, Part.bind_eq_bind, Part.bind_some]
    rfl

/-- One fixed template per digit. The empty literal evaluates to the high 1. -/
def literal (x : List Bool) : Code :=
  x.foldr (fun b c => Code.comp (digitCode b) c) (Code.comp Code.succ Code.zero)

theorem eval_literal (x : List Bool) (j : ℕ) :
    (literal x).eval j = Part.some (payload x) := by
  induction x with
  | nil => exact Code.eval_const 1 j
  | cons b x ih =>
    change (Code.comp (digitCode b) (literal x)).eval j = _
    rw [Code.eval]
    dsimp only
    rw [ih, Part.bind_eq_bind, Part.bind_some, eval_digitCode, payload_cons]

open Primrec in
theorem literal_pr : Primrec literal := by
  have hd : Primrec digitCode := Primrec.cond .id (const _) (const _)
  exact list_foldr (h := fun _ p => Code.comp (digitCode p.1) p.2) .id (const _)
    (Primrec₂.mk (Code.comp_prim.comp (hd.comp (fst.comp snd)) (snd.comp snd)))

theorem literal_size (x : List Bool) : sizeOf (literal x) ≤ 3 + 20 * x.length := by
  induction x with
  | nil => decide
  | cons b x ih =>
    change sizeOf (Code.comp (digitCode b) (literal x)) ≤ _
    have hd : sizeOf (digitCode b) ≤ 19 := by cases b <;> decide
    rw [Code.comp.sizeOf_spec, List.length_cons]
    omega

/-- The input of the newly produced program is ignored. -/
def compactCode (c : Code) (x : List Bool) : Code := c.comp (literal x)

theorem compactCode_pr (c : Code) : Primrec (compactCode c) :=
  Code.comp_prim.comp (Primrec.const _) literal_pr

theorem compactCode_size (c : Code) (x : List Bool) :
    sizeOf (compactCode c x) ≤ sizeOf c + 4 + 20 * x.length := by
  rw [compactCode, Code.comp.sizeOf_spec]
  have := literal_size x
  omega

theorem eval_compactCode (c : Code) (x : List Bool) (j : ℕ) :
    (compactCode c x).eval j = c.eval (payload x) := by
  rw [compactCode, Code.eval]
  dsimp only
  rw [eval_literal, Part.bind_eq_bind, Part.bind_some]

/-- Uniform specialization of a fixed recognizer. The compact program
halts on one input exactly when it halts on every finite prefix. -/
theorem binary_hardwire {L : List Bool → Prop} (h : REPred L) :
    ∃ c : Code, (∀ x, L x ↔ (c.eval (payload x)).Dom) ∧ Primrec (compactCode c) ∧
      (∀ x, sizeOf (compactCode c x) ≤ sizeOf c + 4 + 20 * x.length) ∧
      (∀ x j, ((compactCode c x).eval j).Dom ↔ L x) ∧
      ∀ x m, PrefixHalts (compactCode c x) m ↔ L x := by
  obtain ⟨c, hc⟩ := binary_program h
  have he (x : List Bool) (j : ℕ) : ((compactCode c x).eval j).Dom ↔ L x := by
    rw [eval_compactCode]
    exact (hc x).symm
  exact ⟨c, hc, compactCode_pr c, compactCode_size c, he, fun x => prefix_constant (he x)⟩

/-- Fixed-width tags in prefix order. The two child encodings, where
present, immediately follow the tag. -/
def serialize : Code → List Bool
  | .zero => [false, false, false]
  | .succ => [false, false, true]
  | .left => [false, true, false]
  | .right => [false, true, true]
  | .pair c d => true :: false :: false :: (serialize c ++ serialize d)
  | .comp c d => true :: false :: true :: (serialize c ++ serialize d)
  | .prec c d => true :: true :: false :: (serialize c ++ serialize d)
  | .rfind' c => true :: true :: true :: serialize c

@[simp] theorem serialize_length (c : Code) : (serialize c).length = 3 * sizeOf c := by
  induction c <;> simp [serialize, *] <;> omega

/-- The code can be recovered even in the presence of an arbitrary suffix. -/
theorem serialize_unique (c d : Code) (u v : List Bool)
    (h : serialize c ++ u = serialize d ++ v) : c = d ∧ u = v := by
  induction c generalizing d u v <;> cases d <;> simp [serialize, List.append_assoc] at h ⊢
  all_goals try exact h
  case rfind'.rfind' =>
    rename_i _ ih _
    exact ih _ _ _ h
  all_goals
    rename_i _ _ ih₁ ih₂ _ _
    obtain ⟨ha, hab⟩ := ih₁ _ _ _ h
    obtain ⟨hb, huv⟩ := ih₂ _ _ _ hab
    exact ⟨⟨ha, hb⟩, huv⟩

open Primrec in
theorem serialize_pr : Primrec serialize := by
  let cat (s : List Bool) (_ _ _ : Code) (u v : List Bool) := s ++ (u ++ v)
  have hc (s : List Bool) : Primrec fun p : Code × Code × Code × List Bool × List Bool =>
      cat s p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 :=
    list_append.comp (const _) (list_append.comp (fst.comp (snd.comp (snd.comp snd)))
      (snd.comp (snd.comp (snd.comp snd))))
  have h := Code.rec_prim (Primrec.id (α := Code))
    (const [false, false, false]) (const [false, false, true])
    (const [false, true, false]) (const [false, true, true])
    (pr := cat [true, false, false]) (hc _)
    (co := cat [true, false, true]) (hc _)
    (pc := cat [true, true, false]) (hc _)
    (rf := fun _ _ u => [true,true,true] ++ u)
    (list_append.comp (const _) (snd.comp snd))
  refine h.of_eq fun c => ?_
  dsimp only [id, Code.recOn, cat, List.cons_append, List.nil_append]
  induction c <;> simp only [Code.recOn, Code.rec, serialize, cat, List.cons_append,
    List.nil_append, *]

def programNumber (c : Code) : ℕ := payload (serialize c)

theorem programNumber_pr : Primrec programNumber := payload_pr.comp serialize_pr

theorem programNumber_pos (c : Code) : 0 < programNumber c := payload_pos _

@[simp] theorem programNumber_log2 (c : Code) : (programNumber c).log2 = 3 * sizeOf c := by
  simp [programNumber]

theorem programNumber_compact (c : Code) (x : List Bool) :
    (programNumber (compactCode c x)).log2 ≤ 3 * sizeOf c + 12 + 60 * x.length := by
  rw [programNumber_log2]
  have := compactCode_size c x
  omega

/-- Read the prefix tree from right to left. The top two stack entries
represent the next left and right children. -/
private def combine (a b c : Bool) (s : List Code) : List Code :=
  bif a then
    bif b then
      bif c then Code.rfind' s.headI :: s.tail
      else Code.prec s.headI s.tail.headI :: s.tail.tail
    else
      bif c then Code.comp s.headI s.tail.headI :: s.tail.tail
      else Code.pair s.headI s.tail.headI :: s.tail.tail
  else
    bif b then
      bif c then Code.right :: s else Code.left :: s
    else
      bif c then Code.succ :: s else Code.zero :: s

private abbrev Frame := List Bool × List Code

private def pushBit (b : Bool) (p : Frame) : Frame :=
  if p.1.length = 2 then ([], combine b p.1.headI p.1.tail.headI p.2)
  else (b :: p.1, p.2)

private theorem parse_fold (c : Code) (s : List Code) :
    (serialize c).foldr pushBit ([], s) = ([], c :: s) := by
  induction c generalizing s <;>
    simp only [serialize, List.foldr_cons, List.foldr_append, List.foldr_nil, *] <;> rfl

open Primrec in
private theorem combine_pr {Y : Type} [Primcodable Y] {a b c : Y → Bool} {s : Y → List Code}
    (ha : Primrec a) (hb : Primrec b) (hc : Primrec c) (hs : Primrec s) :
    Primrec fun y => combine (a y) (b y) (c y) (s y) := by
  have hf := list_headI.comp hs
  have hg := list_headI.comp (list_tail.comp hs)
  have ht := list_tail.comp (list_tail.comp hs)
  exact Primrec.cond ha
    (Primrec.cond hb
      (Primrec.cond hc (list_cons.comp (Code.rfind_prim.comp hf) (list_tail.comp hs))
        (list_cons.comp (Code.prec_prim.comp hf hg) ht))
      (Primrec.cond hc (list_cons.comp (Code.comp_prim.comp hf hg) ht)
        (list_cons.comp (Code.pair_prim.comp hf hg) ht)))
    (Primrec.cond hb
      (Primrec.cond hc (list_cons.comp (const Code.right) hs) (list_cons.comp (const Code.left) hs))
      (Primrec.cond hc (list_cons.comp (const Code.succ) hs) (list_cons.comp (const Code.zero) hs)))

open Primrec in
private theorem pushBit_pr : Primrec₂ pushBit := by
  have hp : Primrec fun p : Bool × Frame => p.2.1 := fst.comp snd
  exact Primrec₂.mk (Primrec.ite (Primrec.eq.comp (list_length.comp hp) (const 2))
    ((const []).pair (combine_pr fst (list_headI.comp hp)
      (list_headI.comp (list_tail.comp hp)) (snd.comp snd)))
    ((list_cons.comp fst hp).pair (snd.comp snd)))

/-- A total decoder. Invalid bit strings have no correctness requirement. -/
def decodeProgram (n : ℕ) : Code := ((unpackWord n).foldr pushBit ([], [])).2.headI

open Primrec in
theorem decodeProgram_pr : Primrec decodeProgram := by
  have hp : Primrec₂ (fun (_ : ℕ) (p : Bool × Frame) => pushBit p.1 p.2) :=
    Primrec₂.mk (pushBit_pr.comp (fst.comp snd) (snd.comp snd))
  exact list_headI.comp (snd.comp (list_foldr unpackWord_pr (const ([], [])) hp))

@[simp] theorem decode_programNumber (c : Code) : decodeProgram (programNumber c) = c := by
  rw [decodeProgram, programNumber, unpack_payload, parse_fold]
  rfl

theorem programNumber_injective : Function.Injective programNumber :=
  Function.LeftInverse.injective decode_programNumber

/-- Specialization with one computable positive binary program number per
word. The additive constant can depend on the language only. All prefix
endpoints use the same program. -/
theorem numbered_hardwire {L : List Bool → Prop} (h : REPred L) :
    ∃ (e : List Bool → ℕ) (K : ℕ), Primrec e ∧
      (∀ x, 0 < e x ∧ (e x).log2 + 1 ≤ K + 60 * x.length) ∧
      ∀ x m, PrefixHalts (decodeProgram (e x)) m ↔ L x := by
  obtain ⟨c, _, hc, _, _, he⟩ := binary_hardwire h
  refine ⟨fun x => programNumber (compactCode c x), 3 * sizeOf c + 13,
    programNumber_pr.comp hc, fun x => ⟨programNumber_pos _, ?_⟩, ?_⟩
  · have := programNumber_compact c x
    dsimp only
    omega
  · intro x m
    rw [decode_programNumber, he]


/-- The serialized literal emits one fixed fragment per letter. -/
def digitFragment (b : Bool) : List Bool :=
  [true, false, true] ++ serialize (digitCode b)

theorem digitFragment_length (b : Bool) : (digitFragment b).length ≤ 60 := by
  have hd : sizeOf (digitCode b) ≤ 19 := by cases b <;> decide
  rw [digitFragment, List.length_append, serialize_length]
  change 3 + 3 * sizeOf (digitCode b) ≤ 60
  omega

theorem serialize_literal (x : List Bool) :
    serialize (literal x) = x.flatMap digitFragment ++ serialize (literal []) := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    change serialize (Code.comp (digitCode b) (literal x)) = _
    simp [serialize, List.flatMap_cons, digitFragment, ih]

/-- Reading a word once in list order suffices to specify the output
digits. Concatenate a fixed prefix, the fragments, and a fixed suffix. -/
theorem serialize_compactCode (c : Code) (x : List Bool) :
    serialize (compactCode c x) =
      ([true, false, true] ++ serialize c) ++ x.flatMap digitFragment ++ serialize (literal []) := by
  rw [compactCode, serialize, serialize_literal x]
  simp

end LinearTest.Reduction
