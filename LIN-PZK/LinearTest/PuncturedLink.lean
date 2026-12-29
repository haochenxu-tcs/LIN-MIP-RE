import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Upper spectral bound after puncturing a link (P Theorem 4.2, H5)

Weights count directed incidences in the original units. The two links
share a vertex set, with every deleted vertex given remaining degree zero.
Parallel edges add their weights. The loss assumption is required only at
surviving vertices. No regularity assumption is made on either graph.
-/
noncomputable section
namespace LinearTest.PuncturedLink
open Finset

structure Link (V : Type*) where
  w : V → V → ℝ
  nonneg : ∀ i j, 0 ≤ w i j
  symm : ∀ i j, w i j = w j i

namespace Link

variable {V : Type*} [Fintype V] (G H : Link V)

def degree (i : V) : ℝ := ∑ j, G.w i j
def volume : ℝ := ∑ i, G.degree i
def mass (f : V → ℝ) : ℝ := ∑ i, G.degree i * f i
def sq (f : V → ℝ) : ℝ := ∑ i, G.degree i * f i ^ 2
def form (f : V → ℝ) : ℝ := ∑ i, ∑ j, G.w i j * (f i * f j)

/-- Rayleigh bound for the normalized walk, in degree-weighted coordinates. -/
def Upper (γ : ℝ) : Prop :=
  ∀ f : V → ℝ, G.mass f = 0 → G.form f ≤ γ * G.sq f

theorem degree_nonneg (i : V) : 0 ≤ G.degree i :=
  sum_nonneg (fun j _ => G.nonneg i j)

theorem volume_nonneg : 0 ≤ G.volume :=
  sum_nonneg (fun i _ => G.degree_nonneg i)

theorem sq_nonneg' (f : V → ℝ) : 0 ≤ G.sq f :=
  sum_nonneg (fun i _ => mul_nonneg (G.degree_nonneg i) (sq_nonneg _))

theorem degree_pos {i j : V} (h : G.w i j ≠ 0) : 0 < G.degree i :=
  (lt_of_le_of_ne (G.nonneg i j) (Ne.symm h)).trans_le
    (single_le_sum (fun j _ => G.nonneg i j) (mem_univ j))

theorem row_sum (f : V → ℝ) :
    (∑ i, ∑ j, G.w i j * f i) = G.mass f := by
  simp only [mass, degree, sum_mul]

theorem col_sum (f : V → ℝ) :
    (∑ i, ∑ j, G.w i j * f j) = G.mass f := by
  rw [sum_comm, ← G.row_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [G.symm j i]

theorem shift_mass (f : V → ℝ) (c : ℝ) :
    G.mass (fun i => f i - c) = G.mass f - c * G.volume := by
  simp only [mass, volume, mul_sub, sum_sub_distrib, ← sum_mul]
  rw [mul_comm c]

theorem shift_sq (f : V → ℝ) (c : ℝ) :
    G.sq (fun i => f i - c) = G.sq f - 2*c*G.mass f + c^2*G.volume := by
  simp only [sq, mass, volume, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem shift_form (f : V → ℝ) (c : ℝ) :
    G.form (fun i => f i - c) =
      G.form f - c*G.mass f - c*G.mass f + c^2*G.volume := by
  have hv : G.volume = ∑ i, ∑ j, G.w i j := rfl
  calc
    _ = G.form f - c * (∑ i, ∑ j, G.w i j * f i) -
        c * (∑ i, ∑ j, G.w i j * f j) + c^2 * (∑ i, ∑ j, G.w i j) := by
      simp only [form, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    _ = _ := by rw [G.row_sum, G.col_sum, hv]

/-- Center a test function using the original law. -/
theorem uncentered {γ : ℝ} (hg : 0 ≤ γ) (h : G.Upper γ) (hv : 0 < G.volume)
    (f : V → ℝ) :
    G.form f ≤ γ * G.sq f + (G.mass f)^2 / G.volume := by
  let c := G.mass f / G.volume
  have hc : c * G.volume = G.mass f := div_mul_cancel₀ _ hv.ne'
  have hp : c^2 * G.volume = c * G.mass f := by rw [pow_two, mul_assoc, hc]
  have hmg : G.mass (fun i => f i - c) = 0 := by rw [G.shift_mass, hc, sub_self]
  have hfg := h _ hmg
  rw [G.shift_sq, G.shift_form, hp] at hfg
  have he : c * G.mass f = (G.mass f)^2 / G.volume := by
    unfold c
    rw [div_mul_eq_mul_div, pow_two]
  rw [← he]
  have hn : 0 ≤ c * G.mass f := he.symm ▸ div_nonneg (sq_nonneg _) hv.le
  linarith only [hfg, mul_nonneg hg hn]

/-- Extend the test function by zero on deleted vertices. -/
def extend (f : V → ℝ) (i : V) := if 0 < G.degree i then f i else 0

theorem extend_mass (f : V → ℝ) : G.mass (G.extend f) = G.mass f := by
  refine sum_congr rfl fun i _ => ?_
  unfold extend
  split
  · rfl
  · rename_i h
    rw [le_antisymm (not_lt.mp h) (G.degree_nonneg i), zero_mul, zero_mul]

theorem extend_sq (f : V → ℝ) : G.sq (G.extend f) = G.sq f := by
  refine sum_congr rfl fun i _ => ?_
  unfold extend
  split
  · rfl
  · rename_i h
    rw [le_antisymm (not_lt.mp h) (G.degree_nonneg i), zero_mul, zero_mul]

theorem extend_form (f : V → ℝ) : G.form (G.extend f) = G.form f := by
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases h : G.w i j = 0
  · rw [h, zero_mul, zero_mul]
  · have hj : G.w j i ≠ 0 := by rwa [G.symm j i]
    simp only [extend, if_pos (G.degree_pos h), if_pos (G.degree_pos hj)]

theorem form_lower (f : V → ℝ) : -G.sq f ≤ G.form f := by
  have h : 0 ≤ ∑ i, ∑ j,
      (G.w i j * (f i)^2 + G.w i j * (f j)^2 + 2 * (G.w i j * (f i * f j))) := by
    refine sum_nonneg fun i _ => sum_nonneg fun j _ => ?_
    linarith only [mul_nonneg (G.nonneg i j) (sq_nonneg (f i + f j))]
  simp only [sum_add_distrib, ← mul_sum] at h
  rw [G.row_sum (fun i => (f i)^2), G.col_sum (fun i => (f i)^2)] at h
  change 0 ≤ G.sq f + G.sq f + 2 * G.form f at h
  linarith

variable (sub : ∀ i j, H.w i j ≤ G.w i j)

/-- The deleted incidences still have symmetric nonnegative weights. -/
def deleted : Link V where
  w i j := G.w i j - H.w i j
  nonneg i j := sub_nonneg.mpr (sub i j)
  symm i j := by rw [G.symm, H.symm]

theorem deleted_degree (i : V) :
    (G.deleted H sub).degree i = G.degree i - H.degree i := by
  simp only [deleted, degree, sum_sub_distrib]

include sub in
theorem form_comparison (f : V → ℝ) :
    H.form f ≤ G.form f + (G.sq f - H.sq f) := by
  have h := (G.deleted H sub).form_lower f
  have he : (G.deleted H sub).form f = G.form f - H.form f := by
    simp only [deleted, form, sub_mul, sum_sub_distrib]
  have hn : (G.deleted H sub).sq f = G.sq f - H.sq f := by
    simp only [sq, deleted_degree, sub_mul, sum_sub_distrib]
  rw [he, hn] at h
  linarith

variable {η : ℝ} (hη : 0 ≤ η)
    (loss : ∀ i, 0 < H.degree i → G.degree i - H.degree i ≤ η * G.degree i)

/-- Only the lost degree at a surviving vertex is charged. -/
def lost (i : V) : ℝ := if 0 < H.degree i then G.degree i - H.degree i else 0

include sub in
theorem lost_nonneg (i : V) : 0 ≤ G.lost H i := by
  unfold lost
  split
  · rw [← G.deleted_degree H sub]
    exact degree_nonneg _ _
  · exact le_rfl

include hη loss in
theorem lost_bound (i : V) : G.lost H i ≤ η * G.degree i := by
  unfold lost
  split
  · exact loss i ‹_›
  · exact mul_nonneg hη (G.degree_nonneg i)

theorem lost_sq (f : V → ℝ) :
    ∑ i, G.lost H i * (H.extend f i)^2 = G.sq (H.extend f) - H.sq (H.extend f) := by
  unfold sq
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold lost extend
  split <;> ring

include hη loss in
theorem sq_loss (f : V → ℝ) :
    G.sq (H.extend f) - H.sq (H.extend f) ≤ η * G.sq (H.extend f) := by
  rw [← G.lost_sq H f]
  unfold sq
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (G.lost_bound H hη loss i) (sq_nonneg _)

include sub hη loss in
/-- A test function centered in the surviving degrees nearly has mean
zero in the original degrees. No bound is required on deleted vertices. -/
theorem shifted_mass (f : V → ℝ) (hf : H.mass f = 0) :
    (G.mass (H.extend f))^2 ≤ G.volume * (η^2 * G.sq (H.extend f)) := by
  have hmass : ∑ i, G.lost H i * H.extend f i = G.mass (H.extend f) := by
    calc
      _ = G.mass (H.extend f) - H.mass (H.extend f) := by
        unfold mass
        rw [← sum_sub_distrib]
        refine sum_congr rfl fun i _ => ?_
        unfold lost extend
        split <;> ring
      _ = _ := by rw [H.extend_mass, hf, sub_zero]
  have hv : ∑ i, G.lost H i ≤ η * G.volume := by
    rw [volume, mul_sum]
    exact sum_le_sum fun i _ => G.lost_bound H hη loss i
  have h₂ : (∑ i, G.lost H i * H.extend f i) ^ 2 ≤
      (∑ i, G.lost H i) * ∑ i, G.lost H i * (H.extend f i)^2 :=
    sum_sq_le_sum_mul_sum_of_sq_eq_mul _ (fun i _ => G.lost_nonneg H sub i)
      (fun i _ => mul_nonneg (G.lost_nonneg H sub i) (sq_nonneg _)) (fun i _ => by ring)
  rw [hmass, G.lost_sq] at h₂
  have hn : 0 ≤ G.sq (H.extend f) - H.sq (H.extend f) := by
    rw [← G.lost_sq]
    exact sum_nonneg fun i _ => mul_nonneg (G.lost_nonneg H sub i) (sq_nonneg _)
  apply (h₂.trans (mul_le_mul hv (G.sq_loss H hη loss f) hn
    (mul_nonneg hη G.volume_nonneg))).trans
  exact le_of_eq (by ring)

include sub hη loss in
/-- Equation (H5). The bound is on the entire nonconstant subspace,
including all surviving components and both sides of a bipartite link. -/
theorem h5 {γ : ℝ} (hg : 0 ≤ γ) (h : G.Upper γ)
    (hv : 0 < G.volume) (hη' : η < 1) :
    H.Upper ((γ + η + η^2)/(1-η)) := by
  intro f hf
  have hd : 0 < 1-η := sub_pos.mpr hη'
  have hmean : (G.mass (H.extend f))^2 / G.volume ≤ η^2 * G.sq (H.extend f) :=
    (div_le_iff₀ hv).mpr (by rw [mul_comm]; exact G.shifted_mass H sub hη loss f hf)
  have hq := G.uncentered hg h hv (H.extend f)
  have hl := G.sq_loss H hη loss f
  have hn : 0 ≤ γ + η + η^2 := add_nonneg (add_nonneg hg hη) (sq_nonneg _)
  have hsq : (1-η)*G.sq (H.extend f) ≤ H.sq f := by
    rw [H.extend_sq] at hl
    linarith
  have hu := G.form_comparison H sub (H.extend f)
  rw [H.extend_form] at hu
  have he : H.form f ≤ (γ + η + η^2) * G.sq (H.extend f) := by
    linarith only [hu, hl, hq, hmean]
  apply he.trans
  rw [div_mul_eq_mul_div, le_div_iff₀ hd]
  linarith only [mul_le_mul_of_nonneg_left hsq hn]

/-- Local upper bound for a general test, in the probability normalization
used when averaging over links. -/
theorem normalized {γ : ℝ} (h : G.Upper γ) (hv : 0 < G.volume) (f : V → ℝ) :
    G.form f / G.volume ≤ γ * (G.sq f / G.volume) +
      (1-γ) * (G.mass f / G.volume)^2 := by
  let c := G.mass f / G.volume
  have hc : c * G.volume = G.mass f := div_mul_cancel₀ _ hv.ne'
  have hp : c^2 * G.volume = c * G.mass f := by rw [pow_two, mul_assoc, hc]
  have hmg : G.mass (fun i => f i - c) = 0 := by rw [G.shift_mass, hc, sub_self]
  have hfg := h _ hmg
  rw [G.shift_sq, G.shift_form, hp] at hfg
  change _ ≤ γ * (G.sq f / G.volume) + (1-γ) * c^2
  rw [div_le_iff₀ hv, add_mul, mul_assoc, div_mul_cancel₀ _ hv.ne', mul_assoc, hp]
  linarith

/-- A function constant across edges of positive weight is constant on
the entire positive-degree support when the upper gap is strict. -/
theorem connected {β : ℝ} (h : G.Upper β) (hb : β < 1) (hv : 0 < G.volume)
    (f : V → ℝ) (he : ∀ i j, G.w i j ≠ 0 → f i = f j) :
    ∀ i j, 0 < G.degree i → 0 < G.degree j → f i = f j := by
  let c := G.mass f / G.volume
  let g : V → ℝ := fun i => f i - c
  have hc : c * G.volume = G.mass f := div_mul_cancel₀ _ hv.ne'
  have hmg : G.mass g = 0 := by unfold g; rw [G.shift_mass, hc, sub_self]
  have hfg := h g hmg
  have heq : G.form g = G.sq g := by
    change G.form g = G.mass (fun i => (g i)^2)
    rw [← G.row_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases hw : G.w i j = 0
    · rw [hw, zero_mul, zero_mul]
    · have hij : g i = g j := congrArg (· - c) (he i j hw)
      rw [hij, pow_two]
  rw [heq] at hfg
  have hz : G.sq g = 0 := by
    exact le_antisymm (le_of_not_gt fun hp =>
      not_le_of_gt (mul_lt_of_lt_one_left hp hb) hfg) (G.sq_nonneg' g)
  have hg (i : V) (hi : 0 < G.degree i) : f i = c := by
    have hz' : G.degree i * g i ^ 2 = 0 :=
      (sum_eq_zero_iff_of_nonneg
        (fun j _ => mul_nonneg (G.degree_nonneg j) (sq_nonneg (g j)))).mp hz i (mem_univ i)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hz').resolve_left hi.ne'))
  exact fun i j hi hj => (hg i hi).trans (hg j hj).symm

/-- On a bipartite link a sign change on one side negates the quadratic
form. Orthogonality to constants and the bipartition gives the two-sided
Rayleigh estimate. No lower bound on the full nonconstant space is used. -/
theorem bipartite {β : ℝ} (h : G.Upper β) (σ : V → ℝ) (hs : ∀ i, σ i ^ 2 = 1)
    (hb : ∀ i j, G.w i j ≠ 0 → σ i * σ j = -1)
    (f : V → ℝ) (hm : G.mass f = 0) (hm' : G.mass (fun i => σ i * f i) = 0) :
    |G.form f| ≤ β * G.sq f := by
  have hsq : G.sq (fun i => σ i * f i) = G.sq f := by
    simp only [sq, mul_pow, hs, one_mul]
  have hform : G.form (fun i => σ i * f i) = -G.form f := by
    unfold form
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    by_cases hw : G.w i j = 0
    · simp [hw]
    · rw [mul_mul_mul_comm (σ i) _ (σ j), hb i j hw]
      ring
  have h' := h _ hm'
  rw [hform, hsq] at h'
  exact abs_le.mpr ⟨neg_le.mp h', h _ hm⟩

end Link
end LinearTest.PuncturedLink
