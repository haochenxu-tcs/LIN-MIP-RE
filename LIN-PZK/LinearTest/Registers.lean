import Mathlib.Data.Real.Irrational
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Bounded rational registers

Primary Lemma A.2 and accompanying Lemma 2.2. The input and output are lists of
gates in the same five-operation language over rationals. No directed acyclicity
or distinctness of ports is imposed. A fresh index is reserved for every gate
occurrence. Indices reserved for gates other than products are left unused.
-/

namespace LinearTest.Registers

inductive Gate (α : Type) where
  | zero (i : α)
  | one (i : α)
  | eq (i j : α)
  | add (i j h : α)
  | mul (i j h : α)
  deriving DecidableEq

variable {α : Type} {n : ℕ}

/-- For a binary operation its third port is the output. -/
def Holds (x : α → ℚ) : Gate α → Prop
  | .zero i => x i = 0
  | .one i => x i = 1
  | .eq i j => x i = x j
  | .add i j h => x i + x j = x h
  | .mul i j h => x i * x j = x h

def Solves (C : List (Gate α)) (x : α → ℚ) : Prop := ∀ g ∈ C, Holds x g

inductive Wire (α : Type) (n : ℕ) where
  | unit
  | two
  | root
  | square
  | scale
  | old (i : α)
  | product (k : Fin n)
  deriving DecidableEq

open Wire

instance [Fintype α] [DecidableEq α] : Fintype (Wire α n) := by
  refine ⟨{unit, two, root, square, scale} ∪
    (Finset.univ.image old) ∪ (Finset.univ.image product), ?_⟩
  intro w
  cases w <;> simp

/-- The physical unit and the scale equations are part of the output circuit. -/
def header : List (Gate (Wire α n)) :=
  [.one unit, .add unit unit two, .mul root root square, .add scale square two]

def emit (k : Fin n) : Gate α → List (Gate (Wire α n))
  | .zero i => [.zero (old i)]
  | .one i => [.eq (old i) scale]
  | .eq i j => [.eq (old i) (old j)]
  | .add i j h => [.add (old i) (old j) (old h)]
  | .mul i j h => [.mul (old i) (old j) (product k), .mul scale (old h) (product k)]

/-- The compiler only traverses the finite list, with no access to a solution. -/
def compile (C : List (Gate α)) : List (Gate (Wire α C.length)) :=
  header ++ (List.finRange C.length).flatMap (fun k => emit k (C.get k))

theorem solves_compile_iff (C : List (Gate α)) (r : Wire α C.length → ℚ) :
    Solves (compile C) r ↔ Solves header r ∧ ∀ k, Solves (emit k (C.get k)) r := by
  constructor
  · intro h
    refine ⟨fun g hg => h g (List.mem_append_left _ hg), ?_⟩
    intro k g hg
    exact h g (List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_finRange k, hg⟩))
  · rintro ⟨hh, ht⟩ g hg
    rcases List.mem_append.mp hg with h | h
    · exact hh g h
    · obtain ⟨k, _, hk⟩ := List.mem_flatMap.mp h
      exact ht k g hk

theorem scale_ne_zero (a : ℚ) : 2 - a * a ≠ 0 := by
  intro h
  have ha : a ^ 2 = 2 := by nlinarith
  have hr : (a : ℝ) ^ 2 = 2 := by exact_mod_cast ha
  apply irrational_sqrt_two.ne_rat |a|
  rw [Rat.cast_abs, ← Real.sqrt_sq_eq_abs, hr]

theorem header_iff (r : Wire α n → ℚ) :
    Solves header r ↔ r unit = 1 ∧ r unit + r unit = r two ∧
      r root * r root = r square ∧ r scale + r square = r two := by
  simp [Solves, header, Holds]

theorem header_scale {r : Wire α n → ℚ} (h : Solves header r) :
    r scale = 2 - r root * r root ∧ r scale ≠ 0 := by
  obtain ⟨h1,h2,h3,h4⟩ := (header_iff r).mp h
  have e : r scale = 2 - r root * r root := by linarith
  exact ⟨e, e.symm ▸ scale_ne_zero (r root)⟩

def decode (r : Wire α n → ℚ) (i : α) := r (old i) / r scale

theorem decode_emit {r : Wire α n → ℚ} (hd : r scale ≠ 0)
    (k : Fin n) (g : Gate α) (h : Solves (emit k g) r) : Holds (decode r) g := by
  cases g <;> simp [Solves, emit, Holds, decode] at h ⊢
  · simp [h]
  · rw [h, div_self hd]
  · rw [h]
  · rw [← add_div, h]
  · obtain ⟨h₁,h₂⟩ := h
    field_simp
    rw [h₁, ← h₂]
    ring

/-- No smallness, positivity or integrality assumption is imposed on the
    compiled solution in this direction. -/
theorem sound {C : List (Gate α)} {r : Wire α C.length → ℚ}
    (hr : Solves (compile C) r) : r scale ≠ 0 ∧ Solves C (decode r) := by
  obtain ⟨hh, hg⟩ := (solves_compile_iff C r).mp hr
  have hd := (header_scale hh).2
  refine ⟨hd, ?_⟩
  intro g hmem
  obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hmem
  exact decode_emit hd k (C.get k) (hg k)

/-- Pick a rational square in the open interval just below two. -/
theorem small_scale {ε : ℚ} (hε : 0 < ε) :
    ∃ a : ℚ, 0 < a ∧ a ≤ 2 ∧ 0 < 2 - a * a ∧ 2 - a * a < ε := by
  obtain ⟨a, ha, hl, hu⟩ :=
    exists_pow_btwn (n := 2) (by decide) (sub_lt_self (2 : ℚ) hε) (by norm_num)
  refine ⟨a, ha, ?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg (a-1)]

/-- The product slot stores the common value of the two compiled products. -/
def auxValue (x : α → ℚ) (d : ℚ) : Gate α → ℚ
  | .mul _ _ h => d * (d * x h)
  | _ => 0

def encode (C : List (Gate α)) (x : α → ℚ) (a : ℚ) : Wire α C.length → ℚ
  | unit => 1
  | two => 2
  | root => a
  | square => a * a
  | scale => 2 - a * a
  | old i => (2 - a * a) * x i
  | product k => auxValue x (2 - a * a) (C.get k)

theorem encode_solves {C : List (Gate α)} {x : α → ℚ} (hx : Solves C x) (a : ℚ) :
    Solves (compile C) (encode C x a) := by
  apply (solves_compile_iff C _).mpr
  constructor
  · rw [header_iff]
    norm_num [encode]
  · intro k
    have hk := hx (C.get k) (List.get_mem C k)
    cases he : C.get k <;> rw [he] at hk <;>
      simp [Solves, emit, Holds, encode, he, auxValue, -List.get_eq_getElem] at hk ⊢
    · exact Or.inr hk
    · rw [hk, mul_one]
    · exact Or.inl hk
    · rw [← mul_add, hk]
    · rw [← hk]
      ring


theorem decode_encode (C : List (Gate α)) (x : α → ℚ) (a : ℚ) :
    decode (encode C x a) = x := by
  funext i
  simp [decode, encode, mul_div_cancel_left₀ _ (scale_ne_zero a)]

/-- Uniformly shrink an arbitrary finite tuple of rationals. -/
theorem shrink [Fintype α] (x : α → ℚ) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ℚ, 0 < a ∧ a ≤ 2 ∧ 0 < 2 - a * a ∧ 2 - a * a < 1 ∧
      ((2 - a * a : ℚ) : ℝ) < ε ∧ ∀ i, |(2 - a * a) * x i| ≤ 1 := by
  obtain ⟨q,hq,hqε⟩ := exists_rat_btwn hε
  have hq' : 0 < q := by exact_mod_cast hq
  let R : ℚ := ∑ i, |x i|
  have hR : 0 ≤ R := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  have hR' : 0 < 1 + R := by linarith
  obtain ⟨a,ha,ha2,hd,hd'⟩ :=
    small_scale (lt_min hq' (div_pos zero_lt_one hR'))
  obtain ⟨hdq,hdR⟩ := lt_min_iff.mp hd'
  have hmul := (lt_div_iff₀ hR').mp hdR
  refine ⟨a,ha,ha2,hd,?_,lt_trans ?_ hqε,?_⟩
  · nlinarith [mul_nonneg hd.le hR]
  · exact_mod_cast hdq
  · intro i
    have hi : |x i| ≤ R :=
      Finset.single_le_sum (f := fun j => |x j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
    rw [abs_mul, abs_of_pos hd]
    exact (mul_le_mul_of_nonneg_left (show |x i| ≤ 1 + R by linarith) hd.le).trans hmul.le

theorem aux_bound {x : α → ℚ} {d : ℚ} (hd : 0 < d) (hd1 : d < 1)
    (hx : ∀ i, |d * x i| ≤ 1) (g : Gate α) : |auxValue x d g| ≤ 1 := by
  cases g <;> simp only [auxValue] <;> try norm_num
  rename_i i j h
  rw [abs_mul, abs_of_pos hd]
  exact (mul_le_of_le_one_right hd.le (hx h)).trans hd1.le

/-- The bounded solution preserves the original witness after removing the scale.
    Its scale can be made smaller than any prescribed positive real number. -/
theorem bounded_lift [Fintype α] {C : List (Gate α)} {x : α → ℚ}
    (hx : Solves C x) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : Wire α C.length → ℚ, Solves (compile C) r ∧ r unit = 1 ∧
      0 < r scale ∧ (r scale : ℝ) < ε ∧
      (∀ i, r (old i) = r scale * x i) ∧
      (∀ i, |r (old i)| ≤ 1) ∧ (∀ k, |r (product k)| ≤ 1) ∧
      (∀ w, |r w| ≤ 2) := by
  obtain ⟨a,ha,ha2,hd,hd1,hε',hsmall⟩ := shrink x hε
  have hp := aux_bound hd hd1 hsmall
  refine ⟨encode C x a, encode_solves hx a, rfl, hd, hε', fun _ => rfl, hsmall,
    fun k => hp (C.get k), ?_⟩
  intro w
  cases w with
  | unit => norm_num [encode]
  | two => norm_num [encode]
  | root => simpa only [encode, abs_of_pos ha] using ha2
  | square =>
    simp only [encode, abs_of_pos (mul_pos ha ha)]
    linarith
  | scale =>
    simp only [encode, abs_of_pos hd]
    linarith
  | old i => exact (hsmall i).trans (by norm_num)
  | product k => exact (hp (C.get k)).trans (by norm_num)

/-- Equivalence of unrestricted rational solvability, without boundedness
    hypotheses even on the compiled system. -/
theorem solvable_iff (C : List (Gate α)) :
    (∃ x, Solves C x) ↔ (∃ r, Solves (compile C) r) := by
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨encode C x 1, encode_solves hx 1⟩
  · rintro ⟨r,hr⟩
    exact ⟨decode r, (sound hr).2⟩

end LinearTest.Registers
