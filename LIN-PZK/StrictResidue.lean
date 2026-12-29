import PTView
import StrictArith

/-! Residue registers use their least nonnegative representatives.
Even inverses use only bounded trial multiplication. -/
noncomputable section
namespace Strict
open Fast (Env Small SameArg inp view view_incl view_ext view_alphabet)
open PZK PZK.Input
open scoped Classical
set_option maxHeartbeats 550000

def Reg (e : Env) {m : e.X → ℕ} (u : ∀ x, ZMod (m x)) : Prop :=
  PT e (fun x => (u x).val)

namespace Reg
variable {e : Env} {m : e.X → ℕ} [∀ x, NeZero (m x)]
  {u v : ∀ x, ZMod (m x)}

theorem zero (e : Env) (m : e.X → ℕ) : Reg e (m := m) (fun _ => 0) :=
  (PT.const (e := e) 0).congr fun _ => ZMod.val_zero.symm

omit [∀ x, NeZero (m x)] in
theorem one (hm : PT e m) : Reg e (m := m) (fun _ => 1) :=
  ((PT.const 1).mod hm).congr fun _ => (ZMod.val_one_eq_one_mod _).symm

omit [∀ x, NeZero (m x)] in
theorem cast {a : e.X → ℕ} (ha : PT e a) (hm : PT e m) :
    Reg e (m := m) (fun x => (a x : ZMod (m x))) :=
  (ha.mod hm).congr fun _ => (ZMod.val_natCast _ _).symm

theorem add (hu : Reg e u) (hv : Reg e v) (hm : PT e m) :
    Reg e (fun x => u x + v x) :=
  ((PT.add hu hv).mod hm).congr fun _ => (ZMod.val_add _ _).symm

omit [∀ x, NeZero (m x)] in
theorem mul (hu : Reg e u) (hv : Reg e v) (hm : PT e m) :
    Reg e (fun x => u x * v x) :=
  ((PT.mul hu hv).mod hm).congr fun _ => (ZMod.val_mul _ _).symm

theorem neg (hu : Reg e u) (hm : PT e m) :
    Reg e (fun x => -(u x)) := by
  unfold Reg at *
  refine ((hu.eq (.const 0)).select (.const 0) (hm.sub hu)).congr ?_
  intro x
  by_cases h : u x = 0
  · simp [h]
  letI : NeZero (u x) := ⟨h⟩
  simp only [decide_eq_true_eq,ZMod.val_eq_zero,if_neg h,ZMod.val_neg_of_ne_zero]

theorem sub (hu : Reg e u) (hv : Reg e v) (hm : PT e m) :
    Reg e (fun x => u x - v x) := by
  simp only [sub_eq_add_neg]
  exact hu.add (hv.neg hm) hm

theorem inv (hu : Reg e u) (hm : PT e m) (hb : Small e m) (unit : ∀ x, IsUnit (u x)) :
    Reg e (fun x => (u x)⁻¹) := by
  let p : e.X → ℕ → Prop := fun x k => (u x).val * k % m x = 1 % m x
  let t := fun x => m x - 1
  have h : PT e (fun x => Nat.findGreatest (p x) (t x)) := by
    refine PT.greatest (p := p) (hm.sub (.const 1)) (hb.below fun x => Nat.sub_le _ _) ?_
    let n := fun x => t x + 1
    exact ((((PT.up hu n).mul (PT.index e n)).mod (hm.up n)).eq ((PT.const 1).mod (hm.up n)))
  refine h.congr ?_
  intro x
  have hval (k : ℕ) : p x k ↔ u x * (k : ZMod (m x)) = 1 := by
    apply Iff.trans _ (ZMod.val_injective _).eq_iff
    simp only [p,ZMod.val_mul,ZMod.val_natCast,Nat.mul_mod_mod,ZMod.val_one_eq_one_mod]
  have hi : ((u x)⁻¹).val ≤ t x := by
    have := ZMod.val_lt ((u x)⁻¹)
    unfold t
    omega
  have hex : p x ((u x)⁻¹).val := by
    rw [hval,ZMod.natCast_zmod_val,ZMod.mul_inv_of_unit _ (unit x)]
  have hg := (hval _).mp (Nat.findGreatest_spec hi hex)
  have hEq := (unit x).mul_left_cancel (hg.trans (ZMod.mul_inv_of_unit _ (unit x)).symm)
  have hk : Nat.findGreatest (p x) (t x) < m x := by
    have : Nat.findGreatest (p x) (t x) ≤ t x := Nat.findGreatest_le _
    exact lt_of_le_of_lt this (Nat.sub_lt (NeZero.pos _) Nat.one_pos)
  exact (ZMod.val_natCast_of_lt hk).symm.trans (congrArg ZMod.val hEq)
end Reg

namespace PT
open AddressGroup
variable (e : Env) (c : Nat.Partrec.Code)

theorem placement {j : ∀ x, Fin ((inp e c x).L^8)} (hj : PT e (fun x => (j x).val))
    (a b : Fin 3) :
    PT e (fun x => ((φ (Address.level (inp e c x).m) (j x)).val a b).val) := by
  let m := fun x => 2^(Address.level (inp e c x).m+1)
  let u := fun x => entries (Address.level (inp e c x).m) (j x)
  have hm : PT e m := PT.modulus e c
  have reg (i : Fin 8) : Reg e (m := m) (fun x => u x i) := by
    unfold Reg
    exact ((PT.const 2).mul ((hj.div ((side e c).pow (.const i.val) (.const i.val))).mod
      (side e c))).congr (fun _ => (entry_formula _ _ _).symm)
  have o := Reg.one hm
  have a0 := o.add (reg 0) hm
  have a4 := o.add (reg 4) hm
  have mn : Reg e (m := m) (fun x => minor (u x)) :=
    (a0.mul a4 hm).sub ((reg 1).mul (reg 3) hm) hm
  have rest : Reg e (m := m) (fun x => remainder (u x)) := by
    have l := ((a0.mul (reg 5) hm).mul (reg 7) hm).neg hm
    have r := ((reg 1).mul (reg 5) hm).mul (reg 6) hm
    have s := ((reg 2).mul (reg 3) hm).mul (reg 7) hm
    have t := ((reg 2).mul a4 hm).mul (reg 6) hm
    exact ((l.add r hm).add s hm).sub t hm
  have z := (mn.inv hm (Small.modulus e c) (fun x => minor_unit _ _)).mul (o.sub rest hm) hm
  fin_cases a <;> fin_cases b
  · exact a0
  · exact reg 1
  · exact reg 2
  · exact reg 3
  · exact a4
  · exact reg 5
  · exact reg 6
  · exact reg 7
  · exact z

end PT
end Strict
