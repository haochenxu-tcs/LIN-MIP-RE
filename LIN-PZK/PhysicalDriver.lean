import Routine

/-!
# Realizing a finite bank on the reference stack machine

Every live step uses the prescribed pops and pushes. Once the bank
halts, the machine sends one symbol per step from the designated output
stack. Further steps emit nothing.
-/
noncomputable section
namespace Bridge.Driver
open LinearTest.PolyStack
set_option maxHeartbeats 800000
set_option Elab.async false
attribute [local instance] Bridge.finiteOption

variable {k : ℕ} (C : Core (Fin (k+3))) (o : Fin (k+3))

abbrev Q := Fin (Nat.card (Option C.Q))

def state := Finite.equivFin (Option C.Q)
def symbol (b : Bool) : Fin 2 := ⟨b.toNat,by cases b <;> decide⟩

def action (a : Q C × (Fin (k+3) → Option Bool)) :
    Q C × (Fin (k+3) → Bridge.Word) × List (Fin 2) :=
  match (state C).symm a.1 with
  | some q =>
    let p := C.tick q a.2
    (state C p.1, fun i => (p.2 i).val, [])
  | none => (state C none,fun _ => [],((a.2 o).map symbol).toList)

def machine : Machine where
  states := Nat.card (Option C.Q)
  work := k
  alphabet := 2
  initial := state C (some C.start)
  table := action C o
  push_bound a i := by
    unfold action
    split
    · next q _ => exact ((C.tick q a.2).2 i).property
    · exact Nat.zero_le _
  emit_bound a := by
    unfold action
    split
    · exact Nat.zero_le _
    · cases a.2 o <;> simp

def pack (c : Option C.Q × (Fin (k+3) → Bridge.Word)) (z : List (Fin 2)) :
    (machine C o).Config := (state C c.1,c.2,z)

theorem live (q : C.Q) (s : Fin (k+3) → Bridge.Word) (z : List (Fin 2)) :
    (machine C o).step (pack C o (some q,s) z) = pack C o (C.step q s) z := by
  have h : action C o (state C (some q),heads s) =
      (state C (C.tick q (heads s)).1,fun i => ((C.tick q (heads s)).2 i).val,[]) := by
    simp only [action,Equiv.symm_apply_apply]
  unfold Machine.step
  change (let a := action C o (state C (some q),heads s)
          (a.1,fun i => a.2.1 i ++ (s i).tail,a.2.2 ++ z)) = _
  rw [h]
  rfl

theorem trace {n : ℕ} {s t} (h : C.Trace n s t) (z : List (Fin 2)) :
    (machine C o).step^[n] (pack C o s z) = pack C o t z := by
  induction h with
  | refl => rfl
  | cons q s h ih => rw [Function.iterate_succ_apply,live,ih]

theorem halted (s : Fin (k+3) → Bridge.Word) (z : List (Fin 2)) :
    (machine C o).step (pack C o (none,s) z) =
      pack C o (none,fun i => (s i).tail) (((s o).head?.map symbol).toList ++ z) := by
  have h : action C o (state C none,heads s) =
      (state C none,fun _ => [],((s o).head?.map symbol).toList) := by
    simp only [action,Equiv.symm_apply_apply]
    rfl
  unfold Machine.step
  change (let a := action C o (state C none,heads s)
          (a.1,fun i => a.2.1 i ++ (s i).tail,a.2.2 ++ z)) = _
  rw [h]
  rfl

theorem drain (n : ℕ) (s : Fin (k+3) → Bridge.Word) (z : List (Fin 2))
    (h : (s o).length ≤ n) :
    (machine C o).output ((machine C o).step^[n] (pack C o (none,s) z)) =
      z.reverse.map Fin.val ++ (s o).map Bool.toNat := by
  induction n generalizing s z with
  | zero =>
    have he : s o = [] := List.length_eq_zero_iff.mp (by omega)
    rw [he,List.map_nil,List.append_nil]
    rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply,halted,ih _ _ (by simp;omega)]
    cases s o <;> simp [symbol]

theorem correct {n t : ℕ} {x : Input} {s : Fin (k+3) → Bridge.Word}
    (h : C.Runs t ((machine C o).load n x) s) (ht : t + (s o).length ≤ n) :
    (machine C o).output ((machine C o).execute n x) = (s o).map Bool.toNat := by
  change (machine C o).output ((machine C o).step^[n]
    (pack C o (some C.start,(machine C o).load n x) [])) = _
  have hi : n - t + t = n := Nat.sub_add_cancel (by omega)
  have he := congrArg (fun b : ℕ => (machine C o).step^[b]
    (pack C o (some C.start,(machine C o).load n x) [])) hi
  dsimp only at he
  rw [← he,Function.iterate_add_apply,trace C o h,drain C o _ _ _ (by omega)]
  rfl

end Bridge.Driver
