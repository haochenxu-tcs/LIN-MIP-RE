import LinearTest.Telescope
import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# Fair row-list sampling in Proposition 3.1
A slot after the last row queries the singleton pin. We use the same
number of bits for every word, including the empty one. The extra pin
branch in the final bound is a separate fair coin. All multiplicities
are retained. This calculation concerns values under an assignment.
-/
noncomputable section
namespace LinearTest.Parity
open Finset Words
open scoped BigOperators

abbrev Bits (b : ℕ) := Fin b → Bool

theorem bit_card (b : ℕ) : Fintype.card (Bits b) = 2^b := by
  simp [Bits, Fintype.card_fun]

def slot (b : ℕ) : Bits b ≃ Fin (2^b) :=
  Fintype.equivOfCardEq (by rw [bit_card, Fintype.card_fin])

variable {X : Type*}

/-- Fall back to the pin when the row list runs out. -/
def sample (l : List X) (f : X → ℝ) (pin : ℝ) (i : ℕ) :=
  if h : i < l.length then f l[i] else pin

theorem cover (l : List X) (f : X → ℝ) (hf : ∀ x, 0 ≤ f x) (pin : ℝ) (hp : 0 ≤ pin)
    (b : ℕ) (hb : l.length ≤ 2^b) :
    (l.map f).sum ≤ (2:ℝ)^b * 𝔼 t, sample l f pin (slot b t).val := by
  have he : (l.map f).sum = ∑ i : Fin l.length, sample l f pin i.val := by
    calc
      _ = ((List.ofFn l.get).map f).sum := by rw [List.ofFn_get]
      _ = _ := by
        rw [List.map_ofFn, List.sum_ofFn]
        exact sum_congr rfl fun i _ => by simp [Function.comp, sample, i.isLt]
  have hc : (2:ℝ)^b = Fintype.card (Bits b) := by simp [bit_card]
  rw [he, hc, Fintype.card_mul_expect, Fintype.sum_equiv (slot b)
    (fun t => sample l f pin (slot b t).val) (fun i => sample l f pin i.val) (fun _ => rfl)]
  rw [Fin.sum_univ_eq_sum_range (sample l f pin), Fin.sum_univ_eq_sum_range (sample l f pin)]
  refine sum_le_sum_of_subset_of_nonneg (range_mono hb) ?_
  intro i _ _
  unfold sample
  split
  · exact hf _
  · exact hp

variable {I G : Type*} [Group G] (A : Global I G)
variable {d : G → G → ℝ} (hd : BiInvariant d)

def sampledCost (d : G → G → ℝ) (o : G) (B : Local G) (w : List I) (b : ℕ) :=
  𝔼 t, sample (rows A B w) (fun r => padded d o r ^ 2) (d o 1 ^ 2) (slot b t).val

include hd in
theorem per_word (B : Local G) (w : List I) (o : G) (b : ℕ)
    (hb : (rows A B w).length ≤ 2^b)
    (hp : B.p.v 0 = A.P) (hp' : B.p.v w.length = A.P)
    (hq : B.q.v 0 = A.Q) (hq' : B.q.v w.length = A.Q) :
    d (word (fun i => (A.Y i).x) w) 1 ^ 2 ≤
      32 * ((2:ℝ)^b)^2 * (sampledCost A d o B w b + d o 1 ^ 2) := by
  apply (squared_bound A B hd w o hp hp' hq hq').trans
  let l := rows A B w
  have hl : (l.length : ℝ) ≤ (2:ℝ)^b := by exact_mod_cast hb
  have hs : (l.map fun r => padded d o r ^ 2).sum ≤ (2:ℝ)^b * sampledCost A d o B w b :=
    cover l _ (fun _ => sq_nonneg _) _ (sq_nonneg _) b hb
  have hn : 0 ≤ (l.map fun r => padded d o r ^ 2).sum :=
    List.sum_nonneg (by intro a ha; obtain ⟨r, _, rfl⟩ := List.mem_map.mp ha; exact sq_nonneg _)
  have h₁ := mul_le_mul hl hs hn (show 0 ≤ (2:ℝ)^b by positivity)
  have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hl 2) (sq_nonneg (d o 1))
  apply (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by norm_num : (0:ℝ) ≤ 32)).trans
  exact le_of_eq (by ring)

/-- A bounded word length determines one coin budget for the entire sampler. -/
theorem slots_suffice (B : Local G) (w : List I) {L b : ℕ} (hl : w.length ≤ L)
    (hb : L * (L + 249) ≤ 2 * 2^b) : (rows A B w).length ≤ 2^b := by
  have h := (rows_length A B w).le.trans ((Nat.mul_le_mul hl (Nat.add_le_add_right hl 249)).trans hb)
  omega

include hd in
theorem averaged {T : Type*} [Fintype T] [Nonempty T] (B : T → Local G)
    (w : T → List I) (o : G) {L b : ℕ} (hl : ∀ t, (w t).length ≤ L)
    (hb : L * (L + 249) ≤ 2 * 2^b)
    (hp : ∀ t, (B t).p.v 0 = A.P) (hp' : ∀ t, (B t).p.v (w t).length = A.P)
    (hq : ∀ t, (B t).q.v 0 = A.Q) (hq' : ∀ t, (B t).q.v (w t).length = A.Q) :
    (𝔼 t, d (word (fun i => (A.Y i).x) (w t)) 1 ^ 2) ≤
      64 * ((2:ℝ)^b)^2 * (((𝔼 t, sampledCost A d o (B t) (w t) b) + d o 1 ^ 2) / 2) := by
  apply (expect_le_expect (s := univ) fun t _ => per_word A hd (B t) (w t) o b
    (slots_suffice A _ _ (hl t) hb) (hp t) (hp' t) (hq t) (hq' t)).trans
  rw [← mul_expect, expect_add_distrib, Fintype.expect_const]
  exact le_of_eq (by ring)

end LinearTest.Parity
