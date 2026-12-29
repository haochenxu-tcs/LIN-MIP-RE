import BitCost
import Mathlib.Data.Fintype.BigOperators

/-!
# Evaluation of finite expression trees on bit strings

The same fixed tree has linear intermediate word lengths and quadratic
digit cost in the maximum operand length. The constants may depend on the
tree, including the binary lengths of its literal constants.
-/
namespace PZK.Binary

structure Run where
  out : B
  ticks : ℕ

def copy (w : B) : Run := ⟨w,w.length+1⟩

inductive Op | pair | low | high

def combine (op : Op) (a b : Run) : Run :=
  let x := a.out
  let y := b.out
  let z := match op with
    | .pair => pair x y
    | .low => if less x y then x else y
    | .high => if less x y then y else x
  let cost := match op with
    | .pair => pairSteps x y
    | .low | .high => max x.length y.length + 1
  ⟨z,a.ticks + b.ticks + cost + z.length + 1⟩

def calcBits (r : B) (c : Fin 4 → B) : Expr → Run
  | .lit n => copy n.bits
  | .row => copy r
  | .col i => copy (c i)
  | .pair a b => combine .pair (calcBits r c a) (calcBits r c b)
  | .low a b => combine .low (calcBits r c a) (calcBits r c b)
  | .high a b => combine .high (calcBits r c a) (calcBits r c b)

theorem calcBits_correct (r : B) (c : Fin 4 → B) (e : Expr) :
    val (calcBits r c e).out = e.eval (val r) (fun i => val (c i)) := by
  induction e with
  | lit n => exact val_bits n
  | row | col => rfl
  | pair a b h₁ h₂ => simp only [calcBits,combine,pair_val,h₁,h₂,Expr.eval]
  | low a b h₁ h₂ =>
    simp only [calcBits,combine,Expr.eval,less_spec,h₁,h₂]
    split
    · exact h₁.trans (min_eq_left (by omega)).symm
    · exact h₂.trans (min_eq_right (by omega)).symm
  | high a b h₁ h₂ =>
    simp only [calcBits,combine,Expr.eval,less_spec,h₁,h₂]
    split
    · exact h₂.trans (max_eq_right (by omega)).symm
    · exact h₁.trans (max_eq_left (by omega)).symm

def Fits (n k : ℕ) (a : Run) := a.out.length ≤ k*n ∧ a.ticks ≤ k*n^2

def growth (u v : ℕ) := let t := u+v+1; t + 12*t^2 + 3*t

def coeff : Expr → ℕ
  | .lit k => k.size + 1
  | .row | .col _ => 2
  | .pair a b | .low a b | .high a b => growth (coeff a) (coeff b)

private theorem basic_cost (op : Op) (a b : Run) (m : ℕ)
    (ha : a.out.length ≤ m) (hb : b.out.length ≤ m) :
    (combine op a b).out.length ≤ 3*m+2 ∧
    (combine op a b).ticks ≤ a.ticks + b.ticks + 12*(m+1)^2 + (3*m+2) + 1 := by
  have hm : m+1 ≤ 12*(m+1)^2 := by nlinarith
  cases op with
  | pair =>
    have h := pair_cost _ _ m ha hb
    simp only [combine]
    omega
  | low | high => simp only [combine]; split <;> omega

private theorem combine_fits (op : Op) {a b : Run} {u v n : ℕ} (hn : 1 ≤ n)
    (ha : Fits n u a) (hb : Fits n v b) : Fits n (growth u v) (combine op a b) := by
  have h := basic_cost op a b ((u+v)*n)
    (ha.1.trans (Nat.mul_le_mul_right n (by omega)))
    (hb.1.trans (Nat.mul_le_mul_right n (by omega)))
  let t := u+v+1
  have h₀ : (u+v)*n+1 ≤ t*n := by unfold t; rw [add_mul (u+v) 1,one_mul]; omega
  have h₁ : 3*((u+v)*n)+2+1 ≤ 3*t*n := by rw [mul_assoc]; omega
  have h₂ := Nat.pow_le_pow_left h₀ 2
  have h₃ := Nat.mul_le_mul_left 12 h₂
  rw [mul_pow,← mul_assoc] at h₃
  have h₄ : 3*t*n ≤ 3*t*n^2 := Nat.mul_le_mul_left _ (by nlinarith)
  have h₅ : a.ticks + b.ticks ≤ t*n^2 :=
    (Nat.add_le_add ha.2 hb.2).trans (by rw [← add_mul]; exact Nat.mul_le_mul_right _ (by unfold t; omega))
  change Fits n (t+12*t^2+3*t) _
  unfold Fits
  rw [add_mul _ (3*t) n,add_mul _ (3*t) (n^2),add_mul t (12*t^2) (n^2)]
  omega

theorem calcBits_fits {n : ℕ} (hn : 1 ≤ n) (r : B) (c : Fin 4 → B)
    (hr : r.length ≤ n) (hc : ∀ i, (c i).length ≤ n) (e : Expr) :
    Fits n (coeff e) (calcBits r c e) := by
  induction e with
  | lit k =>
    simp only [Fits,coeff,calcBits,copy,Nat.size_eq_bits_len]
    exact ⟨Nat.le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ hn),
      Nat.le_mul_of_pos_right _ (pow_pos hn _)⟩
  | row =>
    simp only [Fits,coeff,calcBits,copy]
    constructor <;> nlinarith
  | col i =>
    simp only [Fits,coeff,calcBits,copy]
    constructor <;> nlinarith [hc i]
  | pair a b ha hb => exact combine_fits .pair hn ha hb
  | low a b ha hb => exact combine_fits .low hn ha hb
  | high a b ha hb => exact combine_fits .high hn ha hb

theorem eval_bounds (r : ℕ) (c : Fin 4 → ℕ) (e : Expr) {n : ℕ} (hn : 1 ≤ n)
    (hr : r.size ≤ n) (hc : ∀ i, (c i).size ≤ n) :
    (e.eval r c).size ≤ coeff e * n ∧
    (calcBits r.bits (fun i => (c i).bits) e).ticks ≤ coeff e * n^2 := by
  have h := calcBits_fits hn r.bits (fun i => (c i).bits)
    (by rwa [Nat.size_eq_bits_len]) (fun i => by rw [Nat.size_eq_bits_len]; exact hc i) e
  have hs := (size_val _).trans h.1
  simp only [calcBits_correct,val_bits] at hs
  exact ⟨hs,h.2⟩

end PZK.Binary
