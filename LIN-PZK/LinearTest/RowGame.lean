import LinearTest.Sampling
import LinearTest.Game
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation

/-!
# An LCS game for sampled lists of ternary rows (P, Proposition 3.1)

Occurrences of a row in a list retain their multiplicities. Every Bob
identifier is shared across all lists. The sole fresh Bob variable is
the padding bit. The optional negative branch queries the zero pin when
no negative pin is specified. The two bits selecting the branch belong
to the verifier's tape. Incidence sampling is uniform on one or four ports.
-/
noncomputable section
namespace LinearTest.RowGame

open Parity Game Finset
open scoped BigOperators Classical

variable {V : Type} {t : ℕ}

def Good (l : Bits t → List (Triple V)) : Prop :=
  ∀ z, ∀ r ∈ l z, r.1 ≠ r.2.1 ∧ r.1 ≠ r.2.2 ∧ r.2.1 ≠ r.2.2

/-- All list occurrences and both singleton slots. -/
abbrev Θ (l : Bits t → List (Triple V)) := (Σ z, Fin (l z).length) ⊕ Bool

def θ (l : Bits t → List (Triple V)) : Θ l ≃ Fin (Fintype.card (Θ l)) := Fintype.equivFin _

def atRow (l : Bits t → List (Triple V)) (z : Bits t) (i : Fin (l z).length) :=
  θ l (.inl ⟨z,i⟩)

def zero (l : Bits t → List (Triple V)) := θ l (.inr false)

def pin (l : Bits t → List (Triple V)) (j : Option V) :=
  if j.isSome then θ l (.inr true) else zero l

def pick (l : Bits t → List (Triple V)) (z : Bits t) (n : ℕ) :=
  if h : n < (l z).length then atRow l z ⟨n,h⟩ else zero l

/-- An exact reindexing of a bounded fair tape into independent fields. -/
def tape (t b : ℕ) : Bits (t+b+2) ≃ Bits t × Bits b × Bool × Bool :=
  Fintype.equivOfCardEq (by
    simp only [Fintype.card_prod, Fintype.card_bool, bit_card, pow_add, pow_two, mul_assoc])

def draw (b : ℕ) (l : Bits t → List (Triple V)) (j : Option V) (w : Bits (t+b+2)) :=
  let u := tape t b w
  if u.2.2.1 then pick l u.1 (slot b u.2.1).val
  else if u.2.2.2 then pin l j else zero l

def idx (V : Type) [Fintype V] : Option V ≃ Fin (Fintype.card (Option V)) := Fintype.equivFin _

variable [Fintype V]

def ports (r : Triple V) : Fin 4 → Fin (Fintype.card (Option V)) :=
  ![idx V (some r.1), idx V (some r.2.1), idx V (some r.2.2), idx V none]

theorem ports_injective (r : Triple V) (h : r.1 ≠ r.2.1 ∧ r.1 ≠ r.2.2 ∧ r.2.1 ≠ r.2.2) :
    Function.Injective (ports r) := by
  obtain ⟨a,b,c⟩ := h
  intro i k he
  fin_cases i <;> fin_cases k <;> simp [ports, a,b,c, Ne.symm a, Ne.symm b, Ne.symm c] at he ⊢

variable (b : ℕ) (l : Bits t → List (Triple V)) (j : Option V) (good : Good l)

def size : Θ l → ℕ
  | .inl _ => 4
  | .inr _ => 1

def port : (r : Θ l) → Fin (size l r) → Fin (Fintype.card (Option V))
  | .inl ⟨z,i⟩ => ports ((l z).get i)
  | .inr p => fun _ => idx V (if p then j else none)

def sign : Θ l → Bool
  | .inl _ => false
  | .inr p => p && j.isSome

include good in
theorem port_injective (r : Θ l) : Function.Injective (port l j r) := by
  rcases r with ⟨z,i⟩ | p
  · exact ports_injective _ (good _ _ (List.get_mem _ _))
  · intro i k _
    exact Subsingleton.elim (α := Fin 1) i k

def game : LCS where
  tape := t+b+2
  rows := Fintype.card (Θ l)
  vars := Fintype.card (Option V)
  draw := draw b l j
  arity r := size l ((θ l).symm r)
  positive r := by cases (θ l).symm r <;> norm_num [size]
  maxArity := 4
  width r := by cases (θ l).symm r <;> norm_num [size]
  port r := port l j ((θ l).symm r)
  distinct r := port_injective l j good _
  rhs r := sign l j ((θ l).symm r)

theorem arity_four : ArityFour (game b l j good) := (game b l j good).width

theorem shape (r : Fin (game b l j good).rows) :
    (game b l j good).arity r = 1 ∨ (game b l j good).arity r = 4 := by
  change size l ((θ l).symm r) = 1 ∨ size l ((θ l).symm r) = 4
  cases (θ l).symm r <;> simp [size]

theorem row_count : (game b l j good).rows = (∑ z, (l z).length) + 2 := by
  simp only [game, Θ, Fintype.card_sum, Fintype.card_sigma, Fintype.card_bool, Fintype.card_fin]

theorem var_count : (game b l j good).vars = Fintype.card V + 1 := Fintype.card_option

variable (P : (n : ℕ) → (Fin n → Fin (Fintype.card (Option V))) → Bool → Prop)

/-- Transfer any property of a signed row without dependent casts. -/
theorem transfer (r : Θ l) :
    P _ ((game b l j good).port (θ l r)) ((game b l j good).rhs (θ l r)) ↔
    P _ (port l j r) (sign l j r) := by
  change P _ (port l j ((θ l).symm (θ l r))) (sign l j ((θ l).symm (θ l r))) ↔ _
  rw [Equiv.symm_apply_apply]

theorem atRow_iff (z : Bits t) (i : Fin (l z).length)
    (P : (n : ℕ) → (Fin n → Fin (Fintype.card (Option V))) → Bool → Prop) :
    P _ ((game b l j good).port (atRow l z i)) ((game b l j good).rhs (atRow l z i)) ↔
    P 4 (ports ((l z).get i)) false :=
  transfer b l j good P (.inl ⟨z,i⟩)

theorem zero_iff :
    P _ ((game b l j good).port (zero l)) ((game b l j good).rhs (zero l)) ↔
    P 1 (fun _ => idx V none) false :=
  transfer b l j good P (.inr false)

theorem pin_iff :
    P _ ((game b l j good).port (pin l j)) ((game b l j good).rhs (pin l j)) ↔
    P 1 (fun _ => idx V j) j.isSome := by
  cases j with
  | none => exact zero_iff b l none good P
  | some v => exact transfer b l (some v) good P (.inr true)

theorem all_iff :
    (∀ r, P _ ((game b l j good).port r) ((game b l j good).rhs r)) ↔
    (∀ z, ∀ r ∈ l z, P 4 (ports r) false) ∧ P 1 (fun _ => idx V none) false ∧
      P 1 (fun _ => idx V j) j.isSome := by
  constructor
  · intro h
    refine ⟨?_, (zero_iff b l j good P).mp (h _), (pin_iff b l j good P).mp (h _)⟩
    intro z r hr
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hr
    exact (atRow_iff b l j good z i P).mp (h _)
  · rintro ⟨h,h0,hj⟩ r
    obtain ⟨q, rfl⟩ := (θ l).surjective r
    apply (transfer b l j good P q).mpr
    rcases q with ⟨z,i⟩ | ( _ | _ )
    · exact h z _ (List.get_mem _ _)
    · exact h0
    · simpa only [port, sign, size, if_true, Bool.true_and] using hj

/-- Exact incidence branching. There is no rejection or conditioning. -/
theorem draw_fields (z : Bits t) (a : Bits b) (p q : Bool) :
    (game b l j good).draw ((tape t b).symm (z,a,p,q)) =
    if p then pick l z (slot b a).val else if q then pin l j else zero l := by
  simp only [game, draw, Equiv.apply_symm_apply]

private theorem expect_pair {X Y : Type} [Fintype X] [Fintype Y] (f : X × Y → ℝ) :
    (𝔼 p, f p) = 𝔼 x, 𝔼 y, f (x, y) := by
  simp only [Fintype.expect_eq_sum_div_card, Fintype.card_prod, Fintype.sum_prod_type,
    Nat.cast_mul, ← sum_div, div_div_eq_mul_div, div_mul_eq_div_div_swap]

private theorem expect_bool (f : Bool → ℝ) : (𝔼 p, f p) = (f true + f false) / 2 := by
  simp only [Fintype.expect_eq_sum_div_card, Fintype.sum_bool, Fintype.card_bool, Nat.cast_ofNat]

/-- The exact expectation on the bounded tape. When the negative pin is absent,
its quarter of the tape also lands on the very same singleton zero row. -/
theorem law (f : Fin (game b l j good).rows → ℝ) :
    (𝔼 w, f ((game b l j good).draw w)) =
      (𝔼 z, 𝔼 a, f (pick l z (slot b a).val)) / 2 + f (zero l) / 4 + f (pin l j) / 4 := by
  have he : (𝔼 w, f ((game b l j good).draw w)) =
      𝔼 p, f ((game b l j good).draw ((tape t b).symm p)) :=
    (Fintype.expect_equiv (tape t b).symm _ (fun w => f ((game b l j good).draw w))
      (fun _ => rfl)).symm
  rw [he]
  simp only [expect_pair, expect_bool, draw_fields, if_true, Bool.false_eq_true, if_false,
    div_eq_mul_inv, ← expect_mul, expect_add_distrib, Fintype.expect_const]
  ring

end LinearTest.RowGame
