import InputPlan
import InputWork

/-! Arithmetic register implementation of each of the three lottery fields. -/

namespace PZK.Input.Index
open PZK.Input.Work

/-- The low four bits encode a fixed branch. The remaining quotient is
split at the position count. Each projection pays for the full split. -/
def lotteryRun (m b : ℕ) (i : Fin 3) : Work.Run :=
  let N := param m 8
  let a := b % 16
  let q := b / 16
  let j := q % N.out
  let d := q / N.out
  frame (if i.val = 0 then a else if i.val = 1 then j else d)
    20 [m,b,i.val,8,16,0,1,a,q,j,d] [N]

theorem lotteryRun_out (w : Instance) (x : Fin (2^random w)) :
    (lotteryRun w.m x.val 0).out = (branchIndex.symm (lottery w x).1).val ∧
    (lotteryRun w.m x.val 1).out = (lottery w x).2.1.val ∧
    (lotteryRun w.m x.val 2).out = (lottery w x).2.2.val := by
  obtain ⟨hk,hj,hd⟩ := lottery_fields w x
  rw [hk,hj,hd,Equiv.symm_apply_apply]
  simp only [lotteryRun,frame,param_count,w.count_eq]
  exact ⟨rfl,rfl,rfl⟩

theorem lotteryRun_steps (m b : ℕ) (i : Fin 3) :
    (lotteryRun m b i).steps ≤ 160*(m+1)^2 := by
  have h := param_steps m (f:=8) le_rfl
  have hp : 1 ≤ (m+1)^2 := Nat.pow_pos (by omega)
  simp only [lotteryRun,frame,List.foldr_cons,List.foldr_nil]
  omega

private theorem small (n : ℕ) : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self

theorem lotteryRun_width (w : Instance) (x : Fin (2^random w)) (i : Fin 3) :
    (lotteryRun w.m x.val i).width ≤ 160*(w.m+1) := by
  have hb : x.val.size ≤ 4+9*(w.m+1) :=
    (Nat.size_le.mpr x.isLt).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (level_upper _)) _)
  let N := (param w.m 8).out
  let b := x.val
  have hc : (b % 16).size ≤ b.size := Nat.size_le_size (Nat.mod_le _ _)
  have hq : (b / 16).size ≤ b.size := Nat.size_le_size (Nat.div_le_self _ _)
  have hj : (b / 16 % N).size ≤ (b / 16).size := Nat.size_le_size (Nat.mod_le _ _)
  have hd : (b / 16 / N).size ≤ (b / 16).size := Nat.size_le_size (Nat.div_le_self _ _)
  have hv : (if i.val = 0 then b%16 else if i.val = 1 then b/16%N else b/16/N).size ≤ b.size :=
    by split_ifs <;> omega
  have hp := param_width w.m (f:=8) le_rfl
  have hi := small i.val
  have hm := small w.m
  have h8 := small 8
  have h16 := small 16
  simp only [lotteryRun,frame,List.foldr_cons,List.foldr_nil,max_le_iff,Nat.size_zero,Nat.size_one]
  dsimp only [b,N] at hc hq hj hd hv
  omega

end PZK.Input.Index
