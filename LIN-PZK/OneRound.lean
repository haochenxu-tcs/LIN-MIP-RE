import PublicProgram

/-!
# Running one round with a single fair tape

The communicated pair omits the position in Alice's row. The verifier
keeps that position as private state and uses it for grading. The proof
identifies the distribution of the row and the retained position before
forgetting the position. In particular, multiplicities of row tapes and
positions are preserved.
-/
noncomputable section
namespace PZK.Compiled.Program
open LinearTest Parity Game Input Input.Index Finset
open scoped Classical BigOperators
local instance : Fintype template.Token := template.finite_token
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 350000
set_option Elab.async false
attribute [local irreducible] Hon.System.time Hon.System.span Hon.Generate.concrete

/-- The concrete little-endian reader realizes the index used in the
description of public names. -/
theorem index_eq {k : ℕ} (z : Bits k) :
    TestResample.index k z = Flat.bitsEquiv k z := by
  apply (TestResample.index k).symm.injective
  rw [Equiv.symm_apply_apply]
  exact funext fun i => (Flat.bitsEquiv_apply z i).symm

/-- Only the two entries of `sent` are transmitted. -/
structure Round where
  sent : ℕ × ℕ
  single : Bool
  i : Fin (if single then 1 else 4)

def choosePort (s : Bool) (a : Fin 4) : Fin (if s then 1 else 4) :=
  ⟨if s then 0 else a.val,by split_ifs <;> omega⟩

private theorem choose_uniform (s : Bool) (n : ℕ) (h : (if s then 1 else 4) = n)
    (f : Fin n → ℝ) :
    (𝔼 a, f (Fin.cast h (choosePort s a))) = 𝔼 i, f i := by
  subst n
  cases s
  · rfl
  · change (𝔼 _a : Fin 4, f 0) = 𝔼 i : Fin 1, f i
    have he : (fun i : Fin 1 => f i) = fun _ => f 0 :=
      funext fun i => congrArg f (Subsingleton.elim i 0)
    rw [he,Fintype.expect_const,Fintype.expect_const]

namespace Round
variable {R T : Type} [DecidableEq R] [DecidableEq T] {d : ℕ}
    (s : Bits d → TapeRecord R T)

def toss (d : ℕ) : Bits (d+10) ≃ Bits (d+8) × Fin 4 :=
  (Convert.split (d+8) 2).trans
    (Equiv.prodCongr (Equiv.refl _) (TestResample.index 2))

attribute [local irreducible] toss TapeRecord.draw TapeRecord.port TapeRecord.execute

def start (z : Bits (d+8)) (a : Fin 4) : Round :=
  let r := TapeRecord.draw s (TestResample.index _ z).val
  let b := (TapeRecord.execute s r).single
  let i := choosePort b a
  ⟨(r,TapeRecord.port s r i.val),b,i⟩

def sample (t : Bits (d+10)) : Round :=
  let z := toss d t
  start s z.1 z.2

variable {s} {G : LCS} {pin : Fin G.vars} (E : TapeRecord.Public s G pin)

def drawn (z : Bits (d+8)) := G.draw (E.e z)

theorem start_row (z : Bits (d+8)) (a : Fin 4) :
    (start s z a).sent.1 = (E.row (drawn E z)).val := by
  simp only [start,index_eq]
  exact E.draw_eq z

theorem start_width (z : Bits (d+8)) (a : Fin 4) :
    (if (start s z a).single then 1 else 4) = G.arity (drawn E z) := by
  simp only [start,index_eq,E.draw_eq]
  exact E.arity_eq _

def chosen (z : Bits (d+8)) (a : Fin 4) : Fin (G.arity (drawn E z)) :=
  Fin.cast (start_width E z a) (start s z a).i

theorem start_port (z : Bits (d+8)) (a : Fin 4) :
    (start s z a).sent.2 = (E.col (G.port (drawn E z) (chosen E z a))).val := by
  change TapeRecord.port s (start s z a).sent.1 (chosen E z a).val = _
  rw [start_row E]
  exact E.port_eq _ _

theorem chosen_uniform (z : Bits (d+8)) (f : Fin (G.arity (drawn E z)) → ℝ) :
    (𝔼 a, f (chosen E z a)) = 𝔼 i, f i :=
  choose_uniform _ _ (start_width E z 0) f

def row (t : Bits (d+10)) := drawn E (toss d t).1

def port (t : Bits (d+10)) : Fin (G.arity (row E t)) :=
  chosen E (toss d t).1 (toss d t).2

theorem ask (s : Bits d → TapeRecord R T) (t : Bits (d+10)) :
    (sample s t).sent = TapeRecord.ask s (Flat.bitsEquiv _ (toss d t).1).val (toss d t).2 := by
  simp only [sample,start,index_eq,TapeRecord.ask,choosePort]

theorem grade (t : Bits (d+10)) (a : Answer G (row E t)) (b : Bool) :
    TapeRecord.grade s (sample s t).sent.1 (sample s t).i.val (List.ofFn a) b =
      accepts (G:=G) (row E t) (port E t) a b := by
  have hr : (sample s t).sent.1 = (E.row (row E t)).val :=
    start_row E (toss d t).1 (toss d t).2
  rw [hr]
  exact E.grade_correct (row E t) (port E t) a b

theorem law (f : (r : Fin G.rows) → Fin (G.arity r) → ℝ) :
    (𝔼 t, f (row E t) (port E t)) = 𝔼 y, 𝔼 i, f (G.draw y) i := by
  refine (Fintype.expect_equiv (toss d) _
    (fun z => f (drawn E z.1) (chosen E z.1 z.2)) (fun _ => rfl)).trans ?_
  rw [← univ_product_univ,expect_product]
  exact Fintype.expect_equiv E.e _ _ fun z => chosen_uniform E z (f (drawn E z))

/-- A single retained incidence for every fair tape. All declarations
up to this point work uniformly in the alphabets of the row records. -/
structure Correct : Prop where
  ask : ∀ t, (sample s t).sent =
    TapeRecord.ask s (Flat.bitsEquiv _ (toss d t).1).val (toss d t).2
  alice : ∀ t, (sample s t).sent.1 = (E.row (row E t)).val
  bob : ∀ t, (sample s t).sent.2 = (E.col (G.port (row E t) (port E t))).val
  width : ∀ t, (if (sample s t).single then 1 else 4) = G.arity (row E t)
  kept : ∀ t, (sample s t).i.val = (port E t).val
  grade : ∀ t (a : Answer G (row E t)) b,
    TapeRecord.grade s (sample s t).sent.1 (sample s t).i.val (List.ofFn a) b =
      accepts (G:=G) (row E t) (port E t) a b
  law : ∀ f : (r : Fin G.rows) → Fin (G.arity r) → ℝ,
    (𝔼 t, f (row E t) (port E t)) = 𝔼 y, 𝔼 i, f (G.draw y) i

theorem correct : Correct E :=
  ⟨ask s, fun t => start_row E (toss d t).1 (toss d t).2,
   fun t => start_port E (toss d t).1 (toss d t).2,
   fun t => start_width E (toss d t).1 (toss d t).2, fun _ => rfl, grade E, law E⟩

end Round

variable (V : Program)

/-- These two definitions use only the public program and the coins or
answers. No coherence witness is used to generate or grade questions. -/
def sample (x : Word) (t : Bits (V.randomness x)) : Round := Round.sample (V.row x) t

def finish (x : Word) (q : Round) (a : List Bool) (b : Bool) : Bool :=
  V.grade x q.sent.1 q.i.val a b

/-- Correctness on the complete tape with two additional incidence bits.
The witness identifies the two public names with the conceptual game. -/
def OneRound : Prop := ∀ x, Round.Correct (V.namesAt x)

theorem oneRound : V.OneRound := fun x => Round.correct (V.namesAt x)

end PZK.Compiled.Program
