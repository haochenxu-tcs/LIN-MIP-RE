import LinearTest.ArithmeticSequence

/-! # Marginals of a single uniform arithmetic test
We keep the four coordinates in two pairs, so the same lemmas cover
the rational gates and the external tests even when their moduli differ.
-/
noncomputable section
namespace LinearTest.Run
open Probe Finset
open scoped BigOperators Classical

abbrev Pair (M : ℕ) := ZMod M × ZMod M
abbrev Root (N M : ℕ) := Pair N × Pair M
variable {X Y : Type} [Fintype X] [Fintype Y] {ξ : ℝ}

def rate (c : X → Bool) : ℝ := 𝔼 x, bad (c x = true)

theorem rate_count (c : X → Bool) :
    rate c = ((univ.filter (fun x => c x = false)).card : ℝ) / Fintype.card X := by
  have he (x : X) : bad (c x = true) = if c x = false then 1 else 0 := by
    cases h : c x <;> simp [bad]
  simp only [rate,he,Fintype.expect_eq_sum_div_card,sum_boole]

theorem rate_nn (c : X → Bool) : 0 ≤ rate c := by rw [rate_count];positivity

theorem mean_pair (f : X × Y → ℝ) : (𝔼 p, f p) = 𝔼 x, 𝔼 y, f (x,y) := by
  simpa only [univ_product_univ] using expect_product univ univ f

theorem bound {c : X → Bool} (h : rate c ≤ ξ) (P : X → Prop)
    (hp : ∀ x, c x → P x) : (𝔼 x, bad (P x)) ≤ ξ := by
  refine le_trans (expect_le_expect ?_) h
  intro x _
  by_cases he : c x = true
  · simp [bad,he,hp x he]
  · simp only [bad,if_neg he]
    split <;> norm_num

theorem subrate {c d : X → Bool} (h : rate c ≤ ξ) (hd : ∀ x, c x → d x) :
    rate d ≤ ξ := bound h (fun x => d x = true) hd

theorem deterministic [Nonempty X] {c : X → Bool} (h : rate c ≤ ξ) (hs : ξ < 1)
    {P : Prop} (hp : ∀ x, c x → P) : P := by
  by_contra hn
  have hb := bound h (fun _ => P) hp
  rw [Fintype.expect_const,bad,if_neg hn] at hb
  exact (not_le_of_gt hs) hb

theorem proj_left [Nonempty Y] {c : X × Y → Bool} (h : rate c ≤ ξ) (d : X → Bool)
    (hd : ∀ x y, c (x,y) → d x) : rate d ≤ ξ := by
  have hb := subrate (d := fun p => d p.1) h (fun p => hd p.1 p.2)
  simpa only [rate,mean_pair,Fintype.expect_const] using hb

theorem proj_right [Nonempty X] {c : X × Y → Bool} (h : rate c ≤ ξ) (d : Y → Bool)
    (hd : ∀ x y, c (x,y) → d y) : rate d ≤ ξ := by
  have hb := subrate (d := fun p => d p.2) h (fun p => hd p.1 p.2)
  simpa only [rate,mean_pair,Fintype.expect_const] using hb

variable {N M : ℕ} [NeZero N] [NeZero M] {c : Root N M → Bool}

theorem oneTest (h : rate c ≤ ξ) (P : ZMod M → Prop)
    (hp : ∀ z t u, c (z,t,u) → P t) : (𝔼 t, bad (P t)) ≤ ξ := by
  have hb := bound h (fun p => P p.2.1) (fun p => hp _ _ _)
  simpa only [mean_pair,Fintype.expect_const] using hb

theorem twoTest (h : rate c ≤ ξ) (P : ZMod M → ZMod M → Prop)
    (hp : ∀ z t u, c (z,t,u) → P t u) : (𝔼 t, 𝔼 u, bad (P t u)) ≤ ξ := by
  have hb := bound h (fun p => P p.2.1 p.2.2) (fun p => hp _ _ _)
  simpa only [mean_pair,Fintype.expect_const] using hb

theorem rowTest (h : rate c ≤ ξ) (P : ZMod N → ZMod M → Prop)
    (hp : ∀ n m t u, c ((n,m),t,u) → P n t) : (𝔼 n, 𝔼 t, bad (P n t)) ≤ ξ := by
  have hb := bound h (fun p => P p.1.1 p.2.1) (fun p => hp _ _ _ _)
  simpa only [mean_pair,Fintype.expect_const] using hb

theorem pairTest (h : rate c ≤ ξ) (P : Pair N → ZMod M → Prop)
    (hp : ∀ z t u, c (z,t,u) → P z t) : (𝔼 z, 𝔼 t, bad (P z t)) ≤ ξ := by
  have hb := bound h (fun p => P p.1 p.2.1) (fun p => hp _ _ _)
  simpa only [mean_pair,Fintype.expect_const] using hb

inductive Coord | x | y | s
def coord (v : Coord) (z : Pair N) : ZMod N :=
  match v with
  | .x => z.1
  | .y => z.2
  | .s => z.1+z.2

theorem coord_eq (v : Coord) (f : ZMod N → ℝ) :
    (𝔼 p : Pair N, f (coord v p)) = 𝔼 z, f z := by
  have he (x : ZMod N) : (𝔼 y, f (x+y)) = 𝔼 z, f z := by
    rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card]
    exact congrArg (fun a : ℝ => a / Fintype.card (ZMod N)) (Equiv.sum_comp (Equiv.addLeft x) f)
  cases v <;> simp only [coord,mean_pair,he,Fintype.expect_const]

theorem coordTest (h : rate c ≤ ξ) (v : Coord) (P : ZMod N → ZMod M → ZMod M → Prop)
    (hp : ∀ z t u, c (z,t,u) → P (coord v z) t u) :
    (𝔼 z, 𝔼 t, 𝔼 u, bad (P z t u)) ≤ ξ := by
  have hb := bound h (fun p => P (coord v p.1) p.2.1 p.2.2) (fun p => hp _ _ _)
  rw [mean_pair] at hb
  rw [← coord_eq v (fun z => 𝔼 t, 𝔼 u, bad (P z t u))]
  simpa only [mean_pair] using hb

end LinearTest.Run
