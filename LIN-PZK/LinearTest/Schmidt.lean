import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Fintype.Prod

/-!
# Squared Frobenius estimates for P Lemma 3.2, page 9

Matrices are their complex entry functions in a fixed Schmidt basis.
The diagonal has nonnegative entries d i and ∑ i, (d i)^2 = 1.
The spectral integrals use exact finite quadrature on the distinct squared
diagonal entries, so there is no discretization loss or dimension dependence.
-/

namespace LinearTest.Schmidt
open Finset
open scoped ComplexConjugate
noncomputable section

/-- Squared norm of a single entry of AD − DY. -/
def entry (x y : ℝ) (a z : ℂ) : ℝ := ‖a * (y : ℂ) - (x : ℂ) * z‖ ^ 2

/-- The two exact remainder identities avoid division by x²+y². -/
theorem pair_identity (x y : ℝ) (a z : ℂ) :
    entry x y a z + entry y x a z =
      (x-y)^2 * ‖z‖^2 + (x-y)^2 * ‖a‖^2 + 2*x*y*‖a-z‖^2 := by
  simp only [entry, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem pair_estimates {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (a z : ℂ) :
    (x-y)^2 * ‖z‖^2 ≤ entry x y a z + entry y x a z ∧
    (x^2 + y^2) * ‖a-z‖^2 ≤ 2 * (entry x y a z + entry y x a z) := by
  have hn : 0 ≤ 2*x*y*‖a-z‖^2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hx) hy) (sq_nonneg _)
  constructor
  · rw [pair_identity]
    linarith [mul_nonneg (sq_nonneg (x-y)) (sq_nonneg ‖a‖)]
  · have he : 2 * (entry x y a z + entry y x a z) =
        (x^2+y^2)*‖a-z‖^2 + (x-y)^2 * ‖a+z‖^2 + 2*x*y*‖a-z‖^2 := by
      rw [pair_identity]
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
        Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
      ring
    rw [he]
    linarith [mul_nonneg (sq_nonneg (x-y)) (sq_nonneg ‖a+z‖)]

variable {ι : Type*} [Fintype ι]

/-- Unnormalized squared Frobenius norm of AD − DY. -/
def err (d : ι → ℝ) (A Y : ι → ι → ℂ) : ℝ :=
  ∑ i, ∑ j, entry (d i) (d j) (A i j) (Y i j)

/-- Unnormalized squared Frobenius norm of the commutator [D,Y]. -/
def comm (d : ι → ℝ) (Y : ι → ι → ℂ) : ℝ :=
  ∑ i, ∑ j, (d i - d j)^2 * ‖Y i j‖^2

/-- Unnormalized squared Frobenius norm of (A − Y)D. -/
def diff (d : ι → ℝ) (A Y : ι → ι → ℂ) : ℝ :=
  ∑ i, ∑ j, (d j)^2 * ‖A i j - Y i j‖^2

theorem err_nonneg (d : ι → ℝ) (A Y : ι → ι → ℂ) : 0 ≤ err d A Y :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem comm_nonneg (d : ι → ℝ) (Y : ι → ι → ℂ) : 0 ≤ comm d Y :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)

private theorem swap_sum (f : ι → ι → ℝ) :
    (∑ i, ∑ j, (f i j + f j i)) = 2 * ∑ i, ∑ j, f i j := by
  simp only [sum_add_distrib]
  rw [sum_comm (f := fun i j => f j i), two_mul]

theorem frobenius_estimates {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i)
    {A Y : ι → ι → ℂ} (hA : ∀ i j, A j i = conj (A i j))
    (hY : ∀ i j, Y j i = conj (Y i j)) :
    comm d Y ≤ 2 * err d A Y ∧ diff d A Y ≤ 2 * err d A Y := by
  let e := fun i j => entry (d i) (d j) (A i j) (Y i j)
  let f := fun i j => (d j)^2 * ‖A i j - Y i j‖^2
  have es (i j : ι) : e j i = entry (d j) (d i) (A i j) (Y i j) := by
    dsimp [e, entry]
    rw [hA i j, hY i j, ← Complex.norm_conj
      (A i j * (d i : ℂ) - (d j : ℂ) * Y i j), map_sub, map_mul, map_mul,
      Complex.conj_ofReal, Complex.conj_ofReal]
  have fs (i j : ι) : f i j + f j i =
      ((d i)^2 + (d j)^2) * ‖A i j - Y i j‖^2 := by
    dsimp [f]
    rw [hA i j, hY i j, ← map_sub, Complex.norm_conj]
    ring
  constructor
  · change _ ≤ 2 * ∑ i, ∑ j, e i j
    rw [← swap_sum]
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    rw [es i j]
    exact (pair_estimates (hd i) (hd j) (A i j) (Y i j)).1
  · have h : (∑ i, ∑ j, (f i j + f j i)) ≤
        ∑ i, ∑ j, 2 * (e i j + e j i) := by
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro j _
      rw [fs, es i j]
      exact (pair_estimates (hd i) (hd j) (A i j) (Y i j)).2
    simp only [← mul_sum, swap_sum] at h
    change (∑ i, ∑ j, f i j) ≤ 2 * ∑ i, ∑ j, e i j
    linarith

/-- Coarea expression for the squared commutator of the spectral cuts. -/
def variation (d : ι → ℝ) (Y : ι → ι → ℂ) : ℝ :=
  ∑ i, ∑ j, |(d i)^2 - (d j)^2| * ‖Y i j‖^2

/-- Cauchy–Schwarz in the Schmidt basis.  The only use of unitarity is
normalization of every row, and Hermitian symmetry gives the column version. -/
theorem variation_sq_le {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i)
    (hn : ∑ i, (d i)^2 = 1) {Y : ι → ι → ℂ}
    (hY : ∀ i j, Y j i = conj (Y i j))
    (hu : ∀ i, ∑ j, ‖Y i j‖^2 = 1) :
    (variation d Y)^2 ≤ 4 * comm d Y := by
  have hr : (∑ i, ∑ j, (d i)^2 * ‖Y i j‖^2) = 1 := by
    simp only [← mul_sum, hu, mul_one, hn]
  have hc : (∑ i, ∑ j, (d j)^2 * ‖Y i j‖^2) = 1 := by
    rw [sum_comm, ← hr]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
      rw [hY i j, Complex.norm_conj]
  let f := fun a : ι × ι => |d a.1 - d a.2| * ‖Y a.1 a.2‖
  let g := fun a : ι × ι => (d a.1 + d a.2) * ‖Y a.1 a.2‖
  have hf : ∑ a, (f a)^2 = comm d Y := by
    simp only [Fintype.sum_prod_type, f, mul_pow, sq_abs, comm]
  have hg : ∑ a, (g a)^2 ≤ 4 := by
    rw [Fintype.sum_prod_type]
    calc
      _ ≤ ∑ i, ∑ j, (2 * ((d i)^2 * ‖Y i j‖^2) + 2 * ((d j)^2 * ‖Y i j‖^2)) := by
        apply sum_le_sum
        intro i _
        apply sum_le_sum
        intro j _
        dsimp [g]
        nlinarith [mul_nonneg (sq_nonneg (d i - d j)) (sq_nonneg ‖Y i j‖)]
      _ = 4 := by
        simp only [sum_add_distrib, ← mul_sum, hu, mul_one, hn, hr, hc]
        norm_num
  have hfg : ∑ a, f a * g a = variation d Y := by
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    dsimp [f, g]
    rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (hd i) (hd j))]
    ring
  have h := sum_mul_sq_le_sq_mul_sq univ f g
  rw [hfg, hf] at h
  exact h.trans ((mul_le_mul_of_nonneg_left hg (comm_nonneg _ _)).trans_eq (mul_comm _ _))

theorem variation_le {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i)
    (hn : ∑ i, (d i)^2 = 1) {Y : ι → ι → ℂ}
    (hY : ∀ i j, Y j i = conj (Y i j))
    (hu : ∀ i, ∑ j, ‖Y i j‖^2 = 1) :
    variation d Y ≤ 2 * Real.sqrt (comm d Y) := by
  have h := variation_sq_le hd hn hY hu
  nlinarith [Real.sq_sqrt (comm_nonneg d Y), Real.sqrt_nonneg (comm d Y)]

/-- A diagonal entry of the projection onto eigenvalues ≥ t. -/
def bit (t x : ℝ) : ℝ := if t ≤ x then 1 else 0

/-- Exact quadrature for a finite spectrum, obtained by adding the interval
from the previous largest eigenvalue to the new largest eigenvalue. -/
theorem spectrum_weights (s : Finset ℝ) (hs : ∀ x ∈ s, 0 ≤ x) :
    ∃ w : ℝ → ℝ, (∀ t ∈ s, 0 ≤ w t ∧ w t ≤ t) ∧
      ∀ x ∈ s, (∑ t ∈ s, w t * bit t x) = x := by
  induction s using Finset.induction_on_max with
  | h0 => exact ⟨fun _ => 0, by simp, by simp⟩
  | step a s ha ih =>
    have ha0 := hs a (mem_insert_self _ _)
    have has : a ∉ s := fun h => (lt_irrefl a) (ha a h)
    obtain ⟨w, hw, hwx⟩ := ih fun x hx => hs x (mem_insert_of_mem hx)
    have hw0 : 0 ≤ ∑ t ∈ s, w t := sum_nonneg fun t ht => (hw t ht).1
    have hwa : ∑ t ∈ s, w t ≤ a := by
      by_cases h : s.Nonempty
      · have hl := s.max'_mem h
        have he : ∑ t ∈ s, w t = s.max' h := by
          rw [← hwx _ hl]
          apply sum_congr rfl
          intro t ht
          simp [bit, s.le_max' _ ht]
        exact he.le.trans (ha _ hl).le
      · rw [Finset.not_nonempty_iff_eq_empty.mp h, sum_empty]
        exact ha0
    let v := fun t => if t = a then a - ∑ u ∈ s, w u else w t
    have hva : v a = a - ∑ t ∈ s, w t := by simp [v]
    have hv (t) (ht : t ∈ s) : v t = w t := by simp [v, (ha _ ht).ne]
    refine ⟨v, ?_, ?_⟩
    · intro t ht
      rcases mem_insert.mp ht with rfl | h
      · rw [hva]
        exact ⟨sub_nonneg.mpr hwa, sub_le_self _ hw0⟩
      · rw [hv _ h]
        exact hw _ h
    · intro x hx
      rw [sum_insert has, hva]
      rcases mem_insert.mp hx with rfl | h
      · have he : (∑ t ∈ s, v t * bit t x) = ∑ t ∈ s, w t := by
          apply sum_congr rfl
          intro t ht
          simp [hv _ ht, bit, (ha t ht).le]
        rw [he]
        simp [bit]
      · have he : (∑ t ∈ s, v t * bit t x) = ∑ t ∈ s, w t * bit t x := by
          exact sum_congr rfl fun _ ht => by rw [hv _ ht]
        rw [he, hwx _ h]
        simp [bit, not_le.mpr (ha x h)]

theorem cut_difference {s : Finset ℝ} {w : ℝ → ℝ}
    (hw : ∀ x ∈ s, (∑ t ∈ s, w t * bit t x) = x)
    {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) :
    (∑ t ∈ s, w t * (bit t x - bit t y)^2) = |x-y| := by
  have haux (a b : ℝ) (hab : a ≤ b) (ha : a ∈ s) (hb : b ∈ s) :
      (∑ t ∈ s, w t * (bit t a - bit t b)^2) = b - a := by
    calc
      _ = ∑ t ∈ s, (w t * bit t b - w t * bit t a) := by
        apply sum_congr rfl
        intro t _
        by_cases hta : t ≤ a
        · simp [bit, hta, hta.trans hab]
        · by_cases htb : t ≤ b <;> simp [bit, hta, htb]
      _ = _ := by rw [sum_sub_distrib, hw _ hb, hw _ ha]
  rcases le_total x y with h | h
  · rw [haux _ _ h hx hy, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
  · rw [abs_of_nonneg (sub_nonneg.mpr h), ← haux _ _ h hy hx]
    exact sum_congr rfl fun t _ => by rw [sub_sq_comm]

def spectrum (d : ι → ℝ) : Finset ℝ := univ.image (fun i => (d i)^2)

/-- Trace, hence rank, of the diagonal spectral projection. -/
def cutRank (d : ι → ℝ) (t : ℝ) : ℝ := ∑ i, bit t ((d i)^2)

/-- Squared Frobenius norm of (A − Y)Pₜ at threshold t. -/
def cutDiff (d : ι → ℝ) (A Y : ι → ι → ℂ) (t : ℝ) : ℝ :=
  ∑ i, ∑ j, (bit t ((d j)^2))^2 * ‖A i j - Y i j‖^2

/-- Squared Frobenius norm of [Pₜ,Y] at threshold t. -/
def cutComm (d : ι → ℝ) (Y : ι → ι → ℂ) (t : ℝ) : ℝ :=
  ∑ i, ∑ j, (bit t ((d i)^2) - bit t ((d j)^2))^2 * ‖Y i j‖^2

theorem spectrum_mem (d : ι → ℝ) (i : ι) : (d i)^2 ∈ spectrum d :=
  mem_image.mpr ⟨i, mem_univ _, rfl⟩

theorem cutRank_nonneg (d : ι → ℝ) (t : ℝ) : 0 ≤ cutRank d t := by
  apply sum_nonneg
  intro i _
  unfold bit
  split <;> norm_num

theorem cut_error_nonneg (d : ι → ℝ) (A Y : ι → ι → ℂ) (t : ℝ) :
    0 ≤ cutDiff d A Y t + cutComm d Y t :=
  add_nonneg
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))

/-- A single quadrature rule works for all matrices of this dimension.
The indicator in cutDiff is squared to display the Frobenius formula. -/
theorem spectral_quadrature {d : ι → ℝ} (hn : ∑ i, (d i)^2 = 1) :
    ∃ w : ℝ → ℝ, (∀ t ∈ spectrum d, 0 ≤ w t ∧ w t ≤ t) ∧
      (∑ t ∈ spectrum d, w t * cutRank d t) = 1 ∧
      ∀ A Y : ι → ι → ℂ,
        (∑ t ∈ spectrum d, w t * cutDiff d A Y t) = diff d A Y ∧
        (∑ t ∈ spectrum d, w t * cutComm d Y t) = variation d Y := by
  have hs : ∀ x ∈ spectrum d, 0 ≤ x := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    exact sq_nonneg _
  obtain ⟨w, hw, h⟩ := spectrum_weights (spectrum d) hs
  refine ⟨w, hw, ?_, ?_⟩
  · simp only [cutRank, mul_sum]
    rw [sum_comm, ← hn]
    exact sum_congr rfl fun i _ => h _ (spectrum_mem d i)
  · intro A Y
    constructor
    · simp only [cutDiff, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      have hb (t : ℝ) : (bit t ((d j)^2))^2 = bit t ((d j)^2) := by
        unfold bit
        split <;> norm_num
      simp only [hb, ← mul_assoc, ← sum_mul, h _ (spectrum_mem d j)]
    · simp only [cutComm, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      simp only [← mul_assoc, ← sum_mul,
        cut_difference h (spectrum_mem d i) (spectrum_mem d j)]


variable {K : Type*} [Fintype K]

/-- Bound the incidence mean before the common threshold is chosen. -/
theorem averaged_estimate {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i)
    (hn : ∑ i, (d i)^2 = 1) {A Y : K → ι → ι → ℂ}
    (hA : ∀ k i j, A k j i = conj (A k i j))
    (hY : ∀ k i j, Y k j i = conj (Y k i j))
    (hu : ∀ k i, ∑ j, ‖Y k i j‖^2 = 1)
    {μ : K → ℝ} (hμ : ∀ k, 0 ≤ μ k) (ht : ∑ k, μ k = 1)
    {E : ℝ} (hE : (∑ k, μ k * err d (A k) (Y k)) ≤ E) :
    (∑ k, μ k * (diff d (A k) (Y k) + variation d (Y k))) ≤
      2 * E + 2 * Real.sqrt (2 * E) := by
  have hf (k : K) := frobenius_estimates hd (hA k) (hY k)
  have ha : (∑ k, μ k * diff d (A k) (Y k)) ≤ 2 * E := by
    calc
      _ ≤ ∑ k, 2 * (μ k * err d (A k) (Y k)) := by
        apply sum_le_sum
        intro k _
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (hf k).2 (hμ k)
      _ ≤ _ := by rw [← mul_sum]; linarith
  have hb : (∑ k, μ k * (variation d (Y k))^2) ≤ 4 * (2 * E) := by
    calc
      _ ≤ ∑ k, 8 * (μ k * err d (A k) (Y k)) := by
        apply sum_le_sum
        intro k _
        rw [mul_left_comm]
        apply mul_le_mul_of_nonneg_left _ (hμ k)
        linarith [variation_sq_le hd hn (hY k) (hu k), (hf k).1]
      _ ≤ _ := by rw [← mul_sum]; linarith
  have he0 : 0 ≤ E :=
    le_trans (sum_nonneg fun k _ => mul_nonneg (hμ k) (err_nonneg _ _ _)) hE
  have cs := sum_mul_sq_le_sq_mul_sq univ (fun k => Real.sqrt (μ k))
    (fun k => Real.sqrt (μ k) * variation d (Y k))
  simp only [← mul_assoc, ← sq, mul_pow, Real.sq_sqrt (hμ _), ht, one_mul] at cs
  have hc : (∑ k, μ k * variation d (Y k)) ≤ 2 * Real.sqrt (2 * E) := by
    nlinarith [Real.sqrt_nonneg (2*E), Real.sq_sqrt (show 0 ≤ 2*E by linarith)]
  simp only [mul_add, sum_add_distrib]
  exact add_le_add ha hc

/-- One nonempty, positive spectral cut works simultaneously in the mean
over an arbitrary finite incidence law. The right hand side is multiplied
by the rank to avoid any convention for division by zero. -/
theorem common_cut {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i)
    (hn : ∑ i, (d i)^2 = 1) {A Y : K → ι → ι → ℂ}
    (hA : ∀ k i j, A k j i = conj (A k i j))
    (hY : ∀ k i j, Y k j i = conj (Y k i j))
    (hu : ∀ k i, ∑ j, ‖Y k i j‖^2 = 1)
    {μ : K → ℝ} (hμ : ∀ k, 0 ≤ μ k) (ht : ∑ k, μ k = 1)
    {E : ℝ} (hE : (∑ k, μ k * err d (A k) (Y k)) ≤ E) :
    ∃ t ∈ spectrum d, 0 < t ∧ 0 < cutRank d t ∧
      (∑ k, μ k * (cutDiff d (A k) (Y k) t + cutComm d (Y k) t)) ≤
        cutRank d t * (2 * E + 2 * Real.sqrt (2 * E)) := by
  obtain ⟨w, hw, hr, hi⟩ := spectral_quadrature hn
  let cost := fun t => ∑ k, μ k * (cutDiff d (A k) (Y k) t + cutComm d (Y k) t)
  let b := 2 * E + 2 * Real.sqrt (2 * E)
  have hc : (∑ t ∈ spectrum d, w t * cost t) ≤ b := by
    refine le_trans ?_ (averaged_estimate hd hn hA hY hu hμ ht hE)
    simp only [cost, mul_sum]
    rw [sum_comm]
    apply sum_le_sum
    intro k _
    have hcomm (t : ℝ) (v : ℝ) : w t * (μ k * v) = μ k * (w t * v) :=
      mul_left_comm _ _ _
    simp only [hcomm, ← mul_sum, mul_add, sum_add_distrib, (hi (A k) (Y k)).1,
      (hi (A k) (Y k)).2]
    exact le_rfl
  have hpos : ∃ t ∈ spectrum d, 0 < w t * cutRank d t := by
    by_contra h
    push_neg at h
    have h0 := sum_nonpos h
    linarith
  have hc0 (t : ℝ) : 0 ≤ cost t :=
    sum_nonneg fun k _ => mul_nonneg (hμ k) (cut_error_nonneg _ _ _ _)
  by_contra h
  have hlt (t : ℝ) (ts : t ∈ spectrum d) (hp : 0 < w t * cutRank d t) :
      w t * cutRank d t * b < w t * cost t := by
    have ht0 := (hw _ ts).1
    have hwpos : 0 < w t := by
      rcases ht0.eq_or_lt with hzero | hgt
      · rw [← hzero, zero_mul] at hp
        exact False.elim ((lt_irrefl _) hp)
      · exact hgt
    have hrpos : 0 < cutRank d t := by
      rcases (cutRank_nonneg d t).eq_or_lt with hzero | hgt
      · rw [← hzero, mul_zero] at hp
        exact False.elim ((lt_irrefl _) hp)
      · exact hgt
    rw [mul_assoc]
    apply mul_lt_mul_of_pos_left _ hwpos
    exact lt_of_not_ge fun hle =>
      h ⟨t, ts, hwpos.trans_le (hw _ ts).2, hrpos, hle⟩
  have hle (t : ℝ) (ts : t ∈ spectrum d) :
      w t * cutRank d t * b ≤ w t * cost t := by
    rcases (mul_nonneg (hw t ts).1 (cutRank_nonneg d t)).eq_or_lt with hzero | hgt
    · rw [← hzero, zero_mul]
      exact mul_nonneg (hw t ts).1 (hc0 t)
    · exact (hlt t ts hgt).le
  obtain ⟨t, ts, hp⟩ := hpos
  have bad := sum_lt_sum hle ⟨t, ts, hlt t ts hp⟩
  rw [← sum_mul, hr, one_mul] at bad
  exact (not_lt_of_ge hc) bad

end
end LinearTest.Schmidt
