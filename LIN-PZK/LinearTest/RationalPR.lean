import Mathlib.Computability.Primrec
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Exact rational arithmetic for primitive recursive tests

We encode a signed numerator as a difference of naturals and a positive
denominator by its predecessor. No gcd reduction is needed. In particular
every code is valid. The real interpretation lets the tests be compared
directly with the analytic inequalities in a game strategy.
-/

noncomputable section
namespace LinearTest.RationalPR

abbrev Code := ℕ × ℕ × ℕ

def val (x : Code) : ℝ := ((x.1 : ℝ) - (x.2.1 : ℝ)) / ((x.2.2 : ℝ) + 1)

theorem val_surj (q : ℚ) : ∃ c, val c = (q : ℝ) := by
  refine ⟨(q.num.toNat, (-q.num).toNat, q.den.pred), ?_⟩
  have h := congrArg (fun z : ℤ => (z : ℝ)) (Int.toNat_sub_toNat_neg q.num)
  simp only [Int.cast_sub, Int.cast_natCast] at h
  simp only [val, h, ← Nat.cast_succ, Nat.succ_pred_eq_of_pos q.den_pos, Rat.cast_def]

def RatPR {α : Type} [Primcodable α] (f : α → ℝ) : Prop :=
  ∃ c : α → Code, Primrec c ∧ ∀ a, val (c a) = f a

private def addCode (x y : Code) : Code :=
  (x.1 * (y.2.2 + 1) + y.1 * (x.2.2 + 1),
   x.2.1 * (y.2.2 + 1) + y.2.1 * (x.2.2 + 1),
   x.2.2 * (y.2.2 + 1) + y.2.2)

private def mulCode (x y : Code) : Code :=
  (x.1 * y.1 + x.2.1 * y.2.1,
   x.1 * y.2.1 + x.2.1 * y.1,
   x.2.2 * (y.2.2 + 1) + y.2.2)

private theorem val_addCode (x y : Code) : val (addCode x y) = val x + val y := by
  simp only [val, addCode, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
  rw [div_add_div _ _ (by positivity) (by positivity)]
  congr 1 <;> ring

private theorem val_mulCode (x y : Code) : val (mulCode x y) = val x * val y := by
  simp only [val, mulCode, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
  rw [div_mul_div_comm]
  congr 1 <;> ring

variable {α β : Type} [Primcodable α] [Primcodable β]

open Primrec in
private theorem pr_addCode {c d : α → Code} (hc : Primrec c) (hd : Primrec d) :
    Primrec fun a => addCode (c a) (d a) := by
  have cx := fst.comp hc
  have cy := fst.comp (snd.comp hc)
  have cz := snd.comp (snd.comp hc)
  have dx := fst.comp hd
  have dy := fst.comp (snd.comp hd)
  have dz := snd.comp (snd.comp hd)
  have cs := Primrec.succ.comp cz
  have ds := Primrec.succ.comp dz
  exact (Primrec.nat_add.comp (Primrec.nat_mul.comp cx ds) (Primrec.nat_mul.comp dx cs)).pair
    ((Primrec.nat_add.comp (Primrec.nat_mul.comp cy ds) (Primrec.nat_mul.comp dy cs)).pair
    (Primrec.nat_add.comp (Primrec.nat_mul.comp cz ds) dz))

open Primrec in
private theorem pr_mulCode {c d : α → Code} (hc : Primrec c) (hd : Primrec d) :
    Primrec fun a => mulCode (c a) (d a) := by
  have cx := fst.comp hc
  have cy := fst.comp (snd.comp hc)
  have cz := snd.comp (snd.comp hc)
  have dx := fst.comp hd
  have dy := fst.comp (snd.comp hd)
  have dz := snd.comp (snd.comp hd)
  exact (nat_add.comp (nat_mul.comp cx dx) (nat_mul.comp cy dy)).pair
    ((nat_add.comp (nat_mul.comp cx dy) (nat_mul.comp cy dx)).pair
    (nat_add.comp (nat_mul.comp cz (succ.comp dz)) dz))

namespace RatPR
variable {f g : α → ℝ} {n : α → ℕ}

theorem of_eq (hf : RatPR f) (h : ∀ a, f a = g a) : RatPR g := by
  obtain ⟨c, hc, he⟩ := hf
  exact ⟨c, hc, fun a => (he a).trans (h a)⟩

theorem comp {p : β → α} (hf : RatPR f) (hp : Primrec p) :
    RatPR fun b => f (p b) := by
  obtain ⟨c, hc, he⟩ := hf
  exact ⟨_, hc.comp hp, fun b => he (p b)⟩

theorem const (q : ℚ) : RatPR fun _ : α => (q : ℝ) := by
  obtain ⟨c, he⟩ := val_surj q
  exact ⟨_, Primrec.const c, fun _ => he⟩

theorem zero : RatPR fun _ : α => (0 : ℝ) := by
  simpa using (const (α := α) 0)

theorem one : RatPR fun _ : α => (1 : ℝ) := by
  simpa using (const (α := α) 1)

theorem ofNat (hn : Primrec n) : RatPR fun a => (n a : ℝ) :=
  ⟨_, hn.pair (Primrec.const (0, 0)), fun a => by simp [val]⟩

theorem invNat (hn : Primrec n) : RatPR fun a => (n a : ℝ)⁻¹ := by
  have hp : Primrec fun m : ℕ => (1, 0, m) := by
    exact (Primrec.const 1).pair ((Primrec.const 0).pair Primrec.id)
  refine ⟨_, (Primrec.nat_casesOn₁ (0, 0, 0) hp).comp hn, ?_⟩
  intro a
  dsimp only
  cases n a <;> simp [val, one_div]

theorem add (hf : RatPR f) (hg : RatPR g) : RatPR fun a => f a + g a := by
  obtain ⟨c, hc, he⟩ := hf
  obtain ⟨d, hd, he'⟩ := hg
  exact ⟨_, pr_addCode hc hd, fun a => by rw [val_addCode, he, he']⟩

theorem mul (hf : RatPR f) (hg : RatPR g) : RatPR fun a => f a * g a := by
  obtain ⟨c, hc, he⟩ := hf
  obtain ⟨d, hd, he'⟩ := hg
  exact ⟨_, pr_mulCode hc hd, fun a => by rw [val_mulCode, he, he']⟩

theorem neg (hf : RatPR f) : RatPR fun a => -f a := by
  obtain ⟨c, hc, he⟩ := hf
  refine ⟨_, (Primrec.fst.comp (Primrec.snd.comp hc)).pair
    ((Primrec.fst.comp hc).pair (Primrec.snd.comp (Primrec.snd.comp hc))), ?_⟩
  intro a
  simp only [← he, val, ← neg_div, neg_sub]

theorem sub (hf : RatPR f) (hg : RatPR g) : RatPR fun a => f a - g a :=
  (hf.add hg.neg).of_eq fun _ => (sub_eq_add_neg _ _).symm

theorem lt (hf : RatPR f) (hg : RatPR g) : PrimrecPred fun a => f a < g a := by
  obtain ⟨c, hc, he⟩ := hf.sub hg
  apply (Primrec.nat_lt.comp (Primrec.fst.comp hc) (Primrec.fst.comp (Primrec.snd.comp hc))).of_eq
  intro a
  rw [← sub_neg (a := f a) (b := g a), ← show val (c a) = f a - g a from he a, val,
    div_lt_iff₀ (by positivity), zero_mul, sub_neg, Nat.cast_lt]

theorem ite {p : α → Prop} [DecidablePred p] (hp : PrimrecPred p)
    (hf : RatPR f) (hg : RatPR g) : RatPR fun a => if p a then f a else g a := by
  obtain ⟨c, hc, he⟩ := hf
  obtain ⟨d, hd, he'⟩ := hg
  refine ⟨_, Primrec.ite hp hc hd, fun a => ?_⟩
  split <;> simp_all

theorem abs (hf : RatPR f) : RatPR fun a => |f a| := by
  refine (ite (hf.lt zero) hf.neg hf).of_eq fun a => ?_
  split
  · exact (abs_of_neg ‹_›).symm
  · exact (abs_of_nonneg (le_of_not_gt ‹_›)).symm

/-- Bounded sums with a variable upper limit are computed by recursion on
the exact code of the partial sum. -/
theorem sum {f : α × ℕ → ℝ} (hf : RatPR f) (hn : Primrec n) :
    RatPR fun a => ∑ i ∈ Finset.range (n a), f (a, i) := by
  obtain ⟨c, hc, he⟩ := hf
  let step (a : α) (p : ℕ × Code) : Code := addCode p.2 (c (a, p.1))
  have hp : Primrec₂ step :=
    Primrec₂.mk (pr_addCode (Primrec.snd.comp Primrec.snd)
      (hc.comp (Primrec.fst.pair (Primrec.fst.comp Primrec.snd))))
  refine ⟨_, Primrec.nat_rec' hn (Primrec.const (0, 0, 0)) hp, ?_⟩
  intro a
  dsimp only
  induction n a with
  | zero => simp [val]
  | succ m ih =>
    simp only [Nat.rec, step, val_addCode, he, Finset.sum_range_succ]
    rw [← ih]

theorem val {c : α → Code} (hc : Primrec c) : RatPR fun a => RationalPR.val (c a) :=
  ⟨c, hc, fun _ => rfl⟩

end RatPR
end LinearTest.RationalPR
