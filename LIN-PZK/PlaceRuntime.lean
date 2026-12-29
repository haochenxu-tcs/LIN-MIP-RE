import InputAddress
import InputQuery

/-! ## Computing the determinant-one address

The eight free entries are twice the input's base-L digits. Trial inversion
checks all residues including zero. A fixed number of modular operations
computes the minor, the remaining determinant terms, and the final entry.
The charge uses a common register width for all these operations. -/

noncomputable section
namespace PZK.Input.Index
open LinearTest AddressGroup Finset
open scoped Classical Matrix
set_option maxHeartbeats 500000

namespace Place

/-- Scan the interval [0,k) for an inverse. -/
def trial {n : ℕ} (a : ZMod n) : ℕ → ZMod n × ℕ
  | 0 => (0,2)
  | k+1 =>
    let v := trial a k
    (if a * (k : ZMod n) = 1 then k else v.1, v.2 + 10)

theorem trial_hit {n : ℕ} (a : ZMod n) (k : ℕ)
    (h : ∃ i < k, a * (i : ZMod n) = 1) : a * (trial a k).1 = 1 := by
  induction k with
  | zero => obtain ⟨i,h,_⟩ := h; omega
  | succ k ih =>
    simp only [trial]
    split
    · assumption
    next he =>
      obtain ⟨i,hi,hx⟩ := h
      have hn : i ≠ k := fun h => he (h ▸ hx)
      exact ih ⟨i,by omega,hx⟩

theorem trial_inv {n : ℕ} [NeZero n] (a : ZMod n) (h : IsUnit a) :
    (trial a n).1 = a⁻¹ := by
  have he := ZMod.mul_inv_of_unit a h
  apply h.mul_left_cancel
  rw [he]
  exact trial_hit a n ⟨a⁻¹.val,ZMod.val_lt _,by rw [ZMod.natCast_zmod_val,he]⟩

theorem trial_steps {n : ℕ} (a : ZMod n) (k : ℕ) :
    (trial a k).2 = 10*k+2 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [trial]; omega

variable (w : Instance)

abbrev modulus := 2^(Address.level w.m + 1)
abbrev Ring := ZMod (modulus w)

theorem size_bound : modulus w ≤ 2048*(w.m+1) := by
  have hl : w.L ≤ w.L^8 := Nat.le_pow (by decide)
  rw [← w.count_eq] at hl
  have hn := Work.count_upper w.m
  rw [modulus,pow_succ]
  change w.L*2 ≤ _
  omega

def entriesRun (x : Pos w) (i : Fin 8) : Work.Run :=
  let b := (Work.param w.m 1).out
  let t := Work.power b i.val
  let q := x.val / t.out
  let d := q % b
  Work.frame (2*d) 10 [x.val,b,i.val,q,d,2] [t]

theorem entries_eq (x : Pos w) (i : Fin 8) :
    ((entriesRun w x i).out : Ring w) = entries (Address.level w.m) x i := by
  rw [← ZMod.natCast_zmod_val (entries _ x i), entry_formula]
  simp only [entriesRun,Work.frame,Work.power_eq,Work.param_side]
  rfl

theorem entries_steps (x : Pos w) (i : Fin 8) : (entriesRun w x i).steps ≤ 50 := by
  have := Work.power_steps (Work.param w.m 1).out i.val
  simp only [entriesRun,Work.frame,List.foldr_cons,List.foldr_nil]
  omega

private theorem small (n : ℕ) : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self

theorem entries_width (x : Pos w) (i : Fin 8) :
    (entriesRun w x i).width ≤ 4096*(w.m+1) := by
  have hN := Work.count_upper w.m
  have hx := lt_of_lt_of_eq x.isLt w.count_eq.symm
  have hl : (Address.side w.m).size ≤ w.m+2 := by
    rw [Address.side,Nat.size_pow]
    have := level_upper w.m
    omega
  have ht := (Work.power_width (Address.side w.m) i.val).trans
    (Nat.mul_le_mul (show (Address.side w.m).size + 1 ≤ w.m+3 by omega)
      (show i.val+1 ≤ 8 by omega))
  let q := x.val / (Work.power (Address.side w.m) i.val).out
  let d := q % Address.side w.m
  have hq : q ≤ x.val := Nat.div_le_self _ _
  have hd : d ≤ q := Nat.mod_le _ _
  have hu := small q
  have hv := small d
  have ho := small (2*d)
  have hw := small x.val
  have hi := small i.val
  have h2 := small 2
  dsimp only [q,d] at hq hd hu hv ho
  simp only [entriesRun,Work.frame,Work.param_side,List.foldr_cons,List.foldr_nil,max_le_iff]
  omega

/-- Products of two residues fit in the same width, before reduction. -/
theorem product_width (x y : Ring w) :
    (x.val*y.val).size ≤ 4096*(w.m+1) := by
  have h := size_bound w
  have hx := ZMod.val_lt x
  have hy := ZMod.val_lt y
  have hmul : (x.val*y.val).size ≤ x.val.size + y.val.size := by
    rw [Nat.size_le,pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_size_self _) (Nat.lt_size_self _)
  have := small x.val
  have := small y.val
  omega

def digits (x : Pos w) (i : Fin 8) : Ring w := (entriesRun w x i).out

theorem digits_eq (x : Pos w) : digits w x = entries (Address.level w.m) x :=
  funext (entries_eq w x)

def complete (x : Pos w) :=
  let u := digits w x
  let v := trial (minor u) (modulus w)
  fill u (v.1 * (1 - remainder u))

theorem complete_eq (x : Pos w) : complete w x = (place w x).val := by
  simp only [complete,digits_eq]
  rw [trial_inv _ (minor_unit _ x)]
  rfl

theorem complete_det (x : Pos w) : (complete w x).det = 1 := by
  rw [complete_eq]
  exact (place w x).property

/-- The 128 remaining instructions cover fixed straight-line arithmetic on
the nine matrix entries, including reductions and register copies. -/
def steps (x : Pos w) : ℕ :=
  (Work.param w.m 1).steps + (∑ i, (entriesRun w x i).steps) +
    (trial (minor (digits w x)) (modulus w)).2 + 128

theorem steps_le (x : Pos w) : steps w x ≤ 22000*(w.m+1)^2 := by
  have h1 := Work.param_steps w.m (f:=1) (by decide)
  have h2 : (∑ i, (entriesRun w x i).steps) ≤ 400 :=
    (sum_le_sum (s:=univ) (fun i _ => entries_steps w x i)).trans (by simp)
  have h3 := size_bound w
  have h4 : w.m+1 ≤ (w.m+1)^2 := Nat.le_pow (by decide)
  rw [steps,trial_steps]
  omega

end Place

def placeRun (w : Instance) (x : Pos w) : Group w × ℕ :=
  (⟨Place.complete w x,Place.complete_det w x⟩,
    Place.steps w x * (4096*(w.m+1)+1)^2)

theorem placeRun_eq (w : Instance) (x : Pos w) : (placeRun w x).1 = place w x :=
  Subtype.ext (Place.complete_eq w x)

theorem placeRun_le : ∃ C d : ℕ, ∀ w x, (placeRun w x).2 ≤ C * (w.m+1)^d := by
  refine ⟨22000*4097^2,4,fun w x => ?_⟩
  have h : 4096*(w.m+1)+1 ≤ 4097*(w.m+1) := by omega
  exact (Nat.mul_le_mul (Place.steps_le w x) (Nat.pow_le_pow_left h 2)).trans_eq (by ring)

end PZK.Input.Index
