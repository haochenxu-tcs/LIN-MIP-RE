import InputLanguage
import Uniform

/-!
## Linear-clock machines producing the numerical input and the padded length

The first machine emits the fixed recognizer prefix, one bounded fragment
per input bit, the fixed suffix and the high marker bit. The second emits a
fixed initial block and sixty symbols per input bit. Each step emits at most
one symbol. A finite register holds the remaining part of the current block.
-/
noncomputable section
namespace PZK.Input.Transducer
open LinearTest.PolyStack LinearTest.Reduction

abbrev Buffer (m : ℕ) := {x : List Bool // x.length ≤ m}

private noncomputable def finiteBuffer (m : ℕ) : Fintype (Buffer m) := by
  classical
  let f : (Σ i : Fin (m+1), Fin i.val → Bool) → Buffer m :=
    fun x => ⟨List.ofFn x.2,by rw [List.length_ofFn]; exact Nat.le_of_lt_succ x.1.isLt⟩
  apply Fintype.ofSurjective f
  rintro ⟨s,hs⟩
  refine ⟨⟨⟨s.length,Nat.lt_succ_of_le hs⟩,s.get⟩,Subtype.ext ?_⟩
  exact List.ofFn_get s

structure Encoder where
  front : List Bool
  piece : Bool → List Bool
  back : List Bool

namespace Encoder
variable (e : Encoder)

def output (x : List Bool) := e.front ++ x.flatMap e.piece ++ e.back

def limit := e.front.length + (e.piece false).length + (e.piece true).length + e.back.length

private theorem piece_limit (b : Bool) : (e.piece b).length ≤ e.limit := by
  cases b <;> unfold limit <;> omega

abbrev Control := Bool × Buffer e.limit

local instance : Fintype e.Control := by
  letI := finiteBuffer e.limit
  exact inferInstanceAs (Fintype (Bool × Buffer e.limit))

def index : e.Control ≃ Fin (Fintype.card e.Control) := Fintype.equivFin _

def initial : e.Control := (false,⟨e.front,by unfold limit; omega⟩)

/-- The second component tells the machine whether to restore the popped bit. -/
def tick : e.Control → Option Bool → e.Control × Bool × List (Fin 2)
  | (d,⟨b :: s,hs⟩), _ =>
    ((d,⟨s,(List.length_cons ▸ hs : s.length + 1 ≤ e.limit) |> Nat.le_of_succ_le⟩),
      true,[⟨b.toNat,b.toNat_lt⟩])
  | (true,⟨[],_⟩), _ => ((true,⟨[],Nat.zero_le _⟩),false,[])
  | (false,⟨[],_⟩), none => ((true,⟨e.back,by unfold limit; omega⟩),false,[])
  | (false,⟨[],_⟩), some b => ((false,⟨e.piece b,e.piece_limit b⟩),false,[])

private theorem emit (q : e.Control) (b : Option Bool) : (e.tick q b).2.2.length ≤ 1 := by
  rcases q with ⟨d,⟨s,hs⟩⟩
  cases s <;> cases d <;> cases b <;> simp [tick]

private def push (keep : Bool) (v : Fin 3 → Option Bool) (i : Fin 3) : List Bool :=
  if keep then (v i).toList else []

def machine : Machine where
  work := 0
  alphabet := 2
  states := Fintype.card e.Control
  initial := e.index e.initial
  table a :=
    let t := e.tick (e.index.symm a.1) (a.2 0)
    (e.index t.1,push t.2.1 a.2,t.2.2)
  push_bound a i := by
    dsimp only [push]
    split
    · cases a.2 i <;> simp
    · decide
  emit_bound a := e.emit _ _

private def cfg (q : e.Control) (v : Fin 3 → List Bool) (o : List (Fin 2)) : e.machine.Config :=
  (e.index q,v,o)

private def bump (keep : Bool) (v : Fin 3 → List Bool) : Fin 3 → List Bool :=
  fun i => push keep (fun j => (v j).head?) i ++ (v i).tail

private theorem bump_keep (v : Fin 3 → List Bool) : bump true v = v := by
  funext i
  simp only [bump,push,if_true]
  cases v i <;> rfl

private theorem step (q : e.Control) (v : Fin 3 → List Bool) (o : List (Fin 2)) :
    let t := e.tick q (v 0).head?
    e.machine.step (e.cfg q v o) = e.cfg t.1 (bump t.2.1 v) (t.2.2 ++ o) := by
  simp only [Machine.step,Machine.see, machine,cfg,Equiv.symm_apply_apply]
  rfl

def rest (q : e.Control) (x : List Bool) : List Bool :=
  q.2.val ++ if q.1 then [] else x.flatMap e.piece ++ e.back

def cost (q : e.Control) (x : List Bool) : ℕ :=
  (e.rest q x).length + if q.1 then 0 else x.length+1

private theorem tick_rest (q : e.Control) (v : Fin 3 → List Bool) :
    let t := e.tick q (v 0).head?
    (e.rest q (v 0)).map Bool.toNat =
      t.2.2.map Fin.val ++ (e.rest t.1 (bump t.2.1 v 0)).map Bool.toNat := by
  rcases q with ⟨d,⟨s,hs⟩⟩
  cases s with
  | cons b s => simp [tick,rest,bump_keep]
  | nil =>
    cases d
    · have he : bump false v 0 = (v 0).tail := rfl
      cases hx : v 0 <;> simp [tick,rest,he,hx,List.flatMap_cons]
    · simp [tick,rest]

private theorem tick_cost (q : e.Control) (v : Fin 3 → List Bool) :
    let t := e.tick q (v 0).head?
    e.cost t.1 (bump t.2.1 v 0) = e.cost q (v 0) - 1 := by
  rcases q with ⟨d,⟨s,hs⟩⟩
  cases s with
  | cons b s => simp only [tick, cost,rest,bump_keep,List.length_append,List.length_cons]; omega
  | nil =>
    cases d
    · have he : bump false v 0 = (v 0).tail := rfl
      cases hx : v 0 <;> simp only [tick,cost,rest,he,hx,List.flatMap_cons,List.tail_cons,
        List.length_append,List.length_nil,List.length_cons,List.flatMap_nil,
        List.head?_nil,List.head?_cons,if_true,Bool.false_eq_true,if_false] <;> omega
    · simp [tick,cost,rest]

private theorem run_aux (n : ℕ) (q : e.Control) (v : Fin 3 → List Bool) (o : List (Fin 2))
    (hn : e.cost q (v 0) ≤ n) :
    e.machine.output (e.machine.step^[n] (e.cfg q v o)) =
      o.reverse.map Fin.val ++ (e.rest q (v 0)).map Bool.toNat := by
  induction n generalizing q v o with
  | zero =>
    unfold cost at hn
    have hz : (e.rest q (v 0)).length = 0 := by omega
    rw [List.length_eq_zero_iff.mp hz]
    simp [Machine.output,cfg]
  | succ n ih =>
    rw [Function.iterate_succ_apply,e.step]
    have h := e.tick_cost q v
    dsimp only at h ⊢
    rw [ih _ _ _ (h.trans_le (by omega)),e.tick_rest q v]
    let t := e.tick q (v 0).head?
    have hr : t.2.2.reverse = t.2.2 := by
      have hl : t.2.2.length ≤ 1 := e.emit _ _
      generalize t.2.2 = l at *
      cases l with
      | nil => rfl
      | cons x l =>
        have hz : l.length = 0 := by simpa using hl
        rw [List.length_eq_zero_iff.mp hz]
        rfl
    rw [List.reverse_append,hr,List.map_append,List.append_assoc]

private theorem piece_cost (x : List Bool) : (x.flatMap e.piece).length ≤ e.limit * x.length := by
  induction x with
  | nil => simp
  | cons b x ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ, Nat.add_comm (_ * _)]
    exact Nat.add_le_add (e.piece_limit b) ih

def clock : ℕ := 2 * e.limit + 1

theorem run (x : List Bool) (r j : ℕ) :
    e.machine.run e.clock 1 x r j = (e.output x).map Bool.toNat := by
  let n := budget e.clock 1 x
  let v := e.machine.load n (x,r,j)
  have hv : v 0 = x := rfl
  have hb : e.cost e.initial (v 0) ≤ n := by
    rw [hv]
    simp only [cost,rest,initial,Bool.false_eq_true,if_false,List.length_append,n,budget,
      clock,pow_one,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul,Nat.mul_assoc]
    have hm : e.front.length + e.back.length ≤ e.limit := by unfold limit; omega
    have hc := e.piece_cost x
    omega
  change e.machine.output (e.machine.step^[n] (e.cfg e.initial v [])) = _
  rw [e.run_aux _ _ _ _ hb,hv]
  simp [rest,initial,output,List.append_assoc]

theorem computed : Computes fun x _ _ => (e.output x).map Bool.toNat :=
  ⟨e.machine,e.clock,1,e.run⟩

end Encoder

open Nat.Partrec

def program (c : Code) : Encoder where
  front := [true,false,true] ++ serialize c
  piece := digitFragment
  back := serialize (literal []) ++ [true]

def unary (K : ℕ) : Encoder where
  front := List.replicate K false
  piece _ := List.replicate 60 false
  back := []

theorem program_output (c : Code) (x : List Bool) :
    (program c).output x = serialize (compactCode c x) ++ [true] := by
  simp only [Encoder.output,program,serialize_compactCode,List.append_assoc]

private theorem stack_payload (x : List Bool) :
    stackNumber ((x ++ [true]).map Bool.toNat) = payload x := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    rw [List.cons_append,List.map_cons,payload_cons,Nat.bit_val]
    change b.toNat % 2 + 2 * stackNumber ((x ++ [true]).map Bool.toNat) = _
    rw [ih,Nat.mod_eq_of_lt b.toNat_lt,Nat.add_comm]

theorem program_number (c : Code) (x : List Bool) :
    stackNumber (((program c).output x).map Bool.toNat) = programNumber (compactCode c x) := by
  rw [program_output,stack_payload]
  rfl

theorem unary_length (K : ℕ) (x : List Bool) :
    (((unary K).output x).map Bool.toNat).length = K + 60 * x.length := by
  have hc : (x.flatMap (unary K).piece).length = 60 * x.length := by
    induction x with
    | nil => rfl
    | cons b x ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons,Nat.mul_succ,Nat.add_comm (_ * _)]
      simp [unary]
  simp only [Encoder.output,List.length_map,List.length_append,hc]
  simp [unary]

/-- Both data fields use a fixed finite stack machine with a linear clock.
The same pair works for every input and ignores the auxiliary stacks. -/
structure LinearInput (e : PZK.Word → Instance) : Prop where
  program : ∃ (M : Machine) (C : ℕ), ∀ x r j, stackNumber (M.run C 1 x r j) = (e x).E
  length : ∃ (M : Machine) (C : ℕ), ∀ x r j, (M.run C 1 x r j).length = (e x).m


def instanceOfCode (c : Code) (x : PZK.Word) : Instance where
  E := programNumber (compactCode c x)
  m := 3 * sizeOf c + 13 + 60 * x.length
  bound := by
    apply Nat.lt_log2_self.trans_le
    apply Nat.pow_le_pow_right (by decide)
    have hsize := programNumber_compact c x
    omega

theorem linear_code (c : Code) : LinearInput (instanceOfCode c) := by
  let K := 3 * sizeOf c + 13
  constructor
  · exact ⟨(program c).machine,(program c).clock,fun x r j => by
      rw [Encoder.run,program_number]; rfl⟩
  · exact ⟨(unary K).machine,(unary K).clock,fun x r j => by
      rw [Encoder.run,unary_length]; rfl⟩

theorem program_pr (c : Code) : Primrec (fun x => (instanceOfCode c x).E) :=
  programNumber_pr.comp (compactCode_pr c)

theorem length_pr (c : Code) : Primrec (fun x => (instanceOfCode c x).m) :=
  Primrec.nat_add.comp (Primrec.const (3 * sizeOf c + 13))
    (Primrec.nat_mul.comp (Primrec.const 60) Primrec.list_length)

theorem halt_code (c : Code) (x : PZK.Word) :
    Halt (instanceOfCode c x).E ↔ (c.eval (payload x)).Dom := by
  change ((decodeProgram (programNumber (compactCode c x))).eval 0).Dom ↔ _
  rw [decode_programNumber,eval_compactCode]

theorem exists_code {A : PZK.Word → Prop} (h : REPred A) :
    ∃ c : Code, ∀ x, A x ↔ Halt (instanceOfCode c x).E := by
  obtain ⟨c,hc,_⟩ := binary_hardwire h
  exact ⟨c,fun x => (hc x).trans (halt_code c x).symm⟩

theorem count_code (c : Code) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : PZK.Word, 2 ≤ x.length →
      (Address.count (instanceOfCode c x).m : ℝ) ≤ C * scale x.length := by
  let K := 3 * sizeOf c + 13
  exact ⟨2048 * ((K : ℝ) + 60),by positivity,fun x hx => count_affine K _ hx⟩

theorem language_linear {A : PZK.Word → Prop} (h : REPred A) :
    ∃ e : PZK.Word → Instance, LinearInput e ∧
      Primrec (fun x => (e x).E) ∧ Primrec (fun x => (e x).m) ∧
      (∃ K : ℕ, 2 ≤ K ∧ ∀ x, (e x).m = K + 60 * x.length) ∧
      (∀ x, A x ↔ Halt (e x).E) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ x : PZK.Word, 2 ≤ x.length →
        (Address.count (e x).m : ℝ) ≤ C * scale x.length := by
  obtain ⟨c,hc⟩ := exists_code h
  exact ⟨instanceOfCode c,linear_code c,program_pr c,length_pr c,
    ⟨3 * sizeOf c + 13,by omega,fun _ => rfl⟩,hc,count_code c⟩

end PZK.Input.Transducer
