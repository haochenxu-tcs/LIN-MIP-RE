import StackMachineCompiler
import StrictAccess

/-! Compiling the five typed accessors to actual polynomial-clock machines. -/
noncomputable section
namespace Strict
open Fast (Env Small)
open Bridge (W N inputs unary)
open LinearTest Game PZK
open LinearTest.PolyStack (budget)
open scoped Classical
set_option maxHeartbeats 900000
set_option Elab.async false
open Access

theorem machines {F : Family} (h : FieldsPT F)
    (ha : ∀ w, ArityFour (F w))
    (hr : ∀ w, (F w).rows = 2^(F w).tape)
    (hs : PZK.Binary.Bounded (fun w => (F w).rows)) :
    PZK.CountAccess.Access F := by
  obtain ⟨A,D,k⟩ := hs
  let C := A + 4
  let e := inputs C D
  have hrb (w : Word) : (F w).rows ≤ budget C D w :=
    (k w).trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
  have htb (w : Word) : (F w).tape ≤ budget C D w :=
    (Nat.lt_two_pow_self.le.trans (hr w).ge).trans (hrb w)
  have hrc (w : Word) : (F w).rows ≤ 2^budget C D w :=
    (hrb w).trans Nat.lt_two_pow_self.le
  have hac (w : Word) (r : Fin (F w).rows) : (F w).arity r ≤ 2^budget C D w :=
    (ha w r).trans ((show 4 ≤ C from Nat.le_add_left _ _).trans
      ((Nat.le_mul_of_pos_right _ (by positivity : 0 < (w.length+1)^D)).trans
        Nat.lt_two_pow_self.le))
  let r : ∀ x : e.X, Fin (F x.1).rows := fun x => row C D (F x.1) x.1 x.2.1
  let i : ∀ x : e.X, Fin ((F x.1).arity (r x)) := fun x =>
    column C D (F x.1) x.1 x.2.1 x.2.2
  constructor
  · have b : Small e (fun x => (F x.1).tape) :=
      (small_budget C D).below (fun _ => htb _)
    have m := Bridge.stack (C:=C) (D:=D) (f:=fun w _ _ => unary (F w).tape)
      (N.unary (e:=e) (a:=fun x => (F x.1).tape) (realize C D (h.tape e)) b)
    exact ⟨_,m,fun _ => by simp⟩
  · have t := h.draw (e:=e) (first C D)
    have m := Bridge.stack (C:=C) (D:=D) (f:=fun w j _ =>
      ((F w).draw (TapeRecord.coins _ (low (budget C D w) j))).val.bits)
      (realize C D t)
    refine ⟨_,m,fun w j => ?_⟩
    simp only [bits_correct,low_coins (htb w)]
  · have b : Small e (fun x => (F x.1).arity (r x)) :=
      (Small.const 4).below (fun x => ha x.1 (r x))
    have m := Bridge.stack (C:=C) (D:=D) (f:=fun w j _ =>
      unary ((F w).arity (row C D (F w) w j)))
      (N.unary (e:=e) (a:=fun x => (F x.1).arity (r x)) (realize C D (arityPT C D h)) b)
    refine ⟨_,m,fun w j => ?_⟩
    simp only [List.length_map,Bridge.unary_length,row_eq C D j (hrc w)]
  · have t := h.port (e:=e) (r:=r) (i:=i) (rowPT C D h) (columnPT C D h)
    have m := Bridge.stack (C:=C) (D:=D) (f:=fun w j a =>
      ((F w).port (row C D (F w) w j) (column C D (F w) w j a)).val.bits)
      (realize C D t)
    refine ⟨_,m,fun w j a => ?_⟩
    simp only [bits_correct,port_eq C D j a (hrc w) (hac w j)]
  · have t := h.rhs (e:=e) (r:=r) (rowPT C D h)
    have m := Bridge.stack (C:=C) (D:=D) (f:=fun w j _ =>
      ((F w).rhs (row C D (F w) w j)).toNat.bits)
      (realize C D (t.table Bool.toNat))
    refine ⟨_,m,fun w j => ?_⟩
    simp only [List.length_map,row_eq C D j (hrc w)]
    cases (F w).rhs j <;> simp [Nat.size_eq_bits_len]
end Strict
