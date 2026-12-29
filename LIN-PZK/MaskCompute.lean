import MaskBlueprint
import LotteryWork
import InputQuery

/-!
## Dynamic registers of the mask generator

Read the lottery tape in binary order, project the three coordinates,
compute each of the nineteen digit registers using the full arithmetic
query routine, and obtain the sum and carry by two Euclidean divisions.
The only outputs required for the fixed instruction table and group
enumerator are its index and the positions in the address registers.
-/
noncomputable section
namespace PZK.Input.Index.MaskRuntime
open LinearTest Parity Finset
open scoped Classical BigOperators
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 8192
set_option Elab.async false

variable (w : Instance)

abbrev Tape := Bits (random w + width * 101)

/-- Two pieces obtained by restricting to the first and last bits. -/
def split (z : Tape w) := Draw.divide (random w) (width * 101) z

def fields (x : Fin (2^random w)) : Kind16 × Pos w × Digit w :=
  let b := (lotteryRun w.m x.val 0).out
  let j := (lotteryRun w.m x.val 1).out
  let d := (lotteryRun w.m x.val 2).out
  (branchIndex ⟨b,by
      dsimp only [b]; rw [(lotteryRun_out w x).1]; exact Fin.isLt _⟩,
   ⟨j,by dsimp only [j]; rw [(lotteryRun_out w x).2.1]; exact Fin.isLt _⟩,
   (d : ZMod w.L))

theorem fields_eq (x : Fin (2^random w)) : fields w x = lottery w x := by
  obtain ⟨hb,hj,hd⟩ := lotteryRun_out w x
  refine Prod.ext ?_ (Prod.ext (Fin.ext hj) ?_)
  · refine (congrArg branchIndex (Fin.ext hb)).trans (Equiv.apply_symm_apply _ _)
  · change ((lotteryRun w.m x.val 2).out : ZMod w.L) = _
    rw [hd,ZMod.natCast_zmod_val]

/-- Each projection pays for the radix computation, sum, quotient and
remainder, even if one side is discarded. -/
def divideRun (u v : ℕ) (high : Bool) : Work.Run :=
  let L := Work.param w.m 1
  let z := u + v
  let q := z / L.out
  let r := z % L.out
  Work.frame (if high then q else r) 12 [u,v,z,q,r,1,0] [L]

theorem divideRun_eq (u v : ℕ) (high : Bool) :
    (divideRun w u v high).out = if high then (u + v)/w.L else (u + v)%w.L := by
  simp only [divideRun,Work.frame,Work.param_side,Instance.L]

def column (x : Pos w) (i : Fin 19) : Digit w :=
  ((divideRun w (Work.query w.m w.E x.val i.val).out 0 false).out : ZMod w.L)

theorem column_eq (x : Pos w) (i : Fin 19) :
    column w x i = (actual w.E x i : ℕ) := by
  have e : (Work.query w.m w.E x.val i.val).out = actual w.E x i :=
    Work.query_actual w.m w.E x i
  rw [column,e,divideRun_eq,if_neg (by decide),add_zero]
  rw [← ZMod.val_natCast, ZMod.natCast_zmod_val]

def operand (x : Pos w) : Kind16 → Digit w
  | none => 0
  | some none => 1
  | some (some none) => column w x (pos 0)
  | some (some (some b)) => column w x (sym (out b))

theorem operand_eq (x : Pos w) (b : Kind16) : operand w x b = source w x b := by
  rcases b with _|(_|(_|i))
  · rfl
  · rfl
  · rw [operand,source,column_eq,actual_pos,ZMod.natCast_zmod_val]
  · rw [operand,source,column_eq,actual_sym,ZMod.natCast_zmod_val]

def low (a c : Digit w) : Digit w := ((divideRun w a.val c.val false).out : ZMod w.L)

def high (a c : Digit w) : Fin 2 :=
  ⟨(divideRun w a.val c.val true).out,by
    rw [divideRun_eq,if_pos rfl]
    exact Nat.lt_succ_of_le (Carry.carry_le_one a c)⟩

theorem low_eq (a c : Digit w) : low w a c = a + c := by
  apply ZMod.val_injective w.L
  rw [low,divideRun_eq,if_neg (by decide),ZMod.val_natCast,Nat.mod_mod,ZMod.val_add]

theorem high_eq (a c : Digit w) : high w a c = carryBit w a c := by
  apply Fin.ext
  change (divideRun w a.val c.val true).out = (a.val+c.val)/w.L
  rw [divideRun_eq,if_pos rfl]

def positions (b : Kind16) (x : Pos w) (a : Digit w) : Slot → Option (Pos w)
  | .one => none
  | .position => some x
  | .input i => some (AddressDigits.address (column w x i))
  | .first => some (AddressDigits.address a)
  | .second => some (AddressDigits.address (operand w x b))
  | .total => some (AddressDigits.address (low w a (operand w x b)))

theorem positions_eq (b : Kind16) (x : Pos w) (a : Digit w) :
    (fun i => (positions w b x a i).elim (1 : Group w) (place w)) = value w b x a := by
  funext i
  cases i <;> simp only [positions,column_eq,operand_eq,low_eq] <;> rfl

abbrev Data := Index × (Slot → Option (Pos w))

def prepare (z : Tape w) : Data w :=
  let r := split w z
  let (b,x,a) := fields w (AddressDigits.readTape _ r.1)
  ((b,high w a (operand w x b),r.2),positions w b x a)

theorem prepare_eq (z : Tape w) (H : Type) (p : ℕ) :
    emit w H p (lookup (prepare w z).1)
      (fun i => ((prepare w z).2 i).elim (1 : Group w) (place w)) = masks w H p z := by
  let r := split w z
  let u := AddressDigits.readTape (random w) r.1
  have h : fields w u = coinTape w r.1 := fields_eq w u
  change emit w H p (lookup ((fields w u).1,high w (fields w u).2.2
      (operand w (fields w u).2.1 (fields w u).1),r.2))
      (fun i => (positions w (fields w u).1 (fields w u).2.1
          (fields w u).2.2 i).elim 1 (place w)) = _
  rw [positions_eq,high_eq,operand_eq,emit_eq,h]
  rfl

def lotteryC : ℕ := 160*161^2
def queryC : ℕ := 171000000*5201^2
def divideC : ℕ := 140*10402^2

theorem lottery_charge (u : Fin (2^random w)) (i : Fin 3) :
    (lotteryRun w.m u.val i).charge ≤ lotteryC * (w.m+1)^4 := by
  have h : (lotteryRun w.m u.val i).width + 1 ≤ 161*(w.m+1) := by
    have := lotteryRun_width w u i
    omega
  apply (Nat.mul_le_mul (lotteryRun_steps w.m u.val i) (Nat.pow_le_pow_left h 2)).trans
  unfold lotteryC
  exact le_of_eq (by ring)

theorem divide_charge (u v : ℕ) (h : Bool)
    (hu : u.size ≤ 5200 * (w.m+1)) (hv : v.size ≤ 5200 * (w.m+1)) :
    (divideRun w u v h).charge ≤ divideC * (w.m+1)^4 := by
  have hs : (divideRun w u v h).steps ≤ 140*(w.m+1)^2 := by
    have := Work.param_steps w.m (f:=1) (by decide)
    have : 1 ≤ (w.m+1)^2 := Nat.pow_pos (by omega)
    simp only [divideRun,Work.frame,List.foldr_cons,List.foldr_nil]
    omega
  have hw : (divideRun w u v h).width + 1 ≤ 10402*(w.m+1) := by
    have hz : (u+v).size ≤ 5200*(w.m+1)+1 := by
      rw [Nat.size_le,pow_succ,mul_two]
      exact Nat.add_lt_add (Nat.size_le.mp hu) (Nat.size_le.mp hv)
    have hp := Work.param_width w.m (f:=1) (by decide)
    have hq := Nat.size_le_size (Nat.div_le_self (u+v) (Work.param w.m 1).out)
    have hr := Nat.size_le_size (Nat.mod_le (u+v) (Work.param w.m 1).out)
    cases h <;> simp only [divideRun,Work.frame,List.foldr_cons,List.foldr_nil,
      Nat.size_zero,Nat.size_one,Bool.false_eq_true,if_false,if_true] <;> omega
  apply (Nat.mul_le_mul hs (Nat.pow_le_pow_left hw 2)).trans
  unfold divideC
  exact le_of_eq (by ring)

theorem digit_width (a : Digit w) : a.val.size ≤ 5200*(w.m+1) := by
  have ha := a.val_lt
  change a.val < 2 ^ Address.level w.m at ha
  have := Nat.size_le.mpr ha
  have := level_upper w.m
  omega

def columnCharge (x : Pos w) (i : Fin 19) : ℕ :=
  let q := Work.query w.m w.E x.val i.val
  q.charge + (divideRun w q.out 0 false).charge

theorem column_charge (x : Pos w) (i : Fin 19) :
    columnCharge w x i ≤ (queryC + divideC) * (w.m+1)^4 := by
  have hs := Work.query_spec w.bound x i
  rw [columnCharge,add_mul]
  refine Nat.add_le_add hs.2.2.2 (divide_charge w _ _ _ ?_ (by simp))
  refine le_trans ?_ hs.2.2.1
  unfold Work.query
  exact Work.frame_width _ _ _ _

/-- Cost of the varying arithmetic. The fields and columns are stored
in registers, so the sum accounts for every evaluation including any
unused ones. -/
def arithmetic (z : Tape w) : ℕ :=
  let u := AddressDigits.readTape (random w) (split w z).1
  let (b,x,a) := fields w u
  let c := operand w x b
  (∑ i, (lotteryRun w.m u.val i).charge) +
    (∑ i, columnCharge w x i) + (divideRun w a.val c.val false).charge +
    (divideRun w a.val c.val true).charge

def arithmeticC := 3*lotteryC + 19*(queryC + divideC) + divideC + divideC

theorem arithmetic_le (z : Tape w) :
    arithmetic w z ≤ arithmeticC * (w.m+1)^4 := by
  let u := AddressDigits.readTape (random w) (split w z).1
  let b := (fields w u).1
  let x := (fields w u).2.1
  let a := (fields w u).2.2
  let c := operand w x b
  have h₁ := sum_le_sum (s:=univ) (fun i _ => lottery_charge w u i)
  have h₂ := sum_le_sum (s:=univ) (fun i _ => column_charge w x i)
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at h₁ h₂
  have h₃ := divide_charge w _ _ false (digit_width w a) (digit_width w c)
  have h₄ := divide_charge w _ _ true (digit_width w a) (digit_width w c)
  apply (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h₁ h₂) h₃) h₄).trans
  unfold arithmeticC
  exact le_of_eq (by ring)

end PZK.Input.Index.MaskRuntime
