import LinearTest.Coefficient
import Mathlib.Algebra.Order.Round
import Mathlib.Data.Real.Archimedean

/-!
# Honest external coefficients, F.1(i) / 8.1(i)

Construction and pointwise verification at the prescribed mesh, including
the rounding of all phase colors to a finite alphabet. All three probes
for each color use the same function on their respective arguments.
-/

noncomputable section
namespace LinearTest.Coefficient

open Valuation

def mesh : ℤ := 2 ^ 50
def delta : ℝ := 1 / (mesh : ℝ)

/-- Circular distance to zero at most ε, in real representatives. -/
def Near (ε x : ℝ) : Prop := ∃ k : ℤ, |x - (k : ℝ)| ≤ ε

private theorem Near.add {x y r s : ℝ} (h : Near r x) (g : Near s y) :
    Near (r + s) (x + y) := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨l, hl⟩ := g
  refine ⟨k + l, ?_⟩
  rw [Int.cast_add, show x + y - (k + (l : ℝ)) = (x - k) + (y - l) by ring]
  exact (abs_add_le _ _).trans (add_le_add hk hl)

private theorem Near.sub {x y r s : ℝ} (h : Near r x) (g : Near s y) :
    Near (r + s) (x - y) := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨l, hl⟩ := g
  refine ⟨k - l, ?_⟩
  rw [Int.cast_sub, show x - y - (k - (l : ℝ)) = (x - k) - (y - l) by ring]
  exact (abs_sub _ _).trans (add_le_add hk hl)

private theorem Near.transfer {x y r s : ℝ} (h : Near r x) (hxy : x = y) (hrs : r ≤ s) :
    Near s y := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k, hxy ▸ hk.trans hrs⟩

private theorem Near.int_shift {x r : ℝ} (h : Near r x) (m : ℤ) :
    Near r (x + m) := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k + m, ?_⟩
  rw [Int.cast_add, add_sub_add_right_eq_sub]
  exact hk

/-- Nearest grid point modulo one, represented in [0,1). -/
def bin (x : ℝ) : ℝ := ((round (x * mesh) % mesh : ℤ) : ℝ) / mesh

def OnGrid (x : ℝ) : Prop := ∃ k : ℤ, 0 ≤ k ∧ k < mesh ∧ x = (k : ℝ) / mesh

theorem bin_grid (x : ℝ) : OnGrid (bin x) := by
  have hp : 0 < mesh := by norm_num [mesh]
  exact ⟨_, Int.emod_nonneg _ hp.ne', Int.emod_lt_of_pos _ hp, rfl⟩

theorem bin_error (x : ℝ) : Near (delta / 2) (bin x - x) := by
  let n := round (x * mesh)
  have hp : (0 : ℝ) < mesh := by norm_num [mesh]
  have hid : ((n % mesh : ℤ) : ℝ) + (mesh : ℝ) * ((n / mesh : ℤ) : ℝ) = (n : ℝ) := by
    exact_mod_cast Int.emod_add_ediv n mesh
  refine ⟨-(n / mesh), ?_⟩
  rw [Int.cast_neg]
  change |((n % mesh : ℤ) : ℝ) / mesh - x - -((n / mesh : ℤ) : ℝ)| ≤ delta / 2
  rw [show ((n % mesh : ℤ) : ℝ) / mesh - x - -((n / mesh : ℤ) : ℝ) =
      ((n : ℝ) - x * mesh) / mesh by
        field_simp
        linarith only [hid],
    abs_div, abs_of_pos hp, abs_sub_comm]
  have he : |x * mesh - (n : ℝ)| ≤ 1 / 2 := abs_sub_round _
  refine (div_le_div_of_nonneg_right he hp.le).trans ?_
  unfold delta
  exact le_of_eq (by ring)

variable {L M : ℕ} [NeZero L] [NeZero M]

/-- Honest rank-zero color B at external position s. -/
def coarse (s : ZMod L) : ℝ := (round (8 * (s.val : ℝ) / L) : ℝ) / 8

def offset (s a : ZMod L) : ℝ :=
  (round (coarse s + (a.val : ℝ) / L - coarse (s + a)) : ℝ)

theorem coarse_valid (s : ZMod L) :
    ∃ k : ℤ, 0 ≤ k ∧ k ≤ 8 ∧ coarse s = (k : ℝ) / 8 := by
  let r := 8 * (s.val : ℝ) / L
  have hp : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have h₀ : 0 ≤ r := div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hp.le
  have h₁ : r ≤ 8 := by
    apply (div_le_iff₀ hp).mpr
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast s.val_le) (by norm_num)
  obtain ⟨h₂, h₃⟩ := abs_le.mp (abs_sub_round r)
  have hl : (-1 : ℝ) < (round r : ℝ) := by linarith
  have hu : (round r : ℝ) < 9 := by linarith
  have h₄ : (-1 : ℤ) < round r := by exact_mod_cast hl
  have h₅ : round r < 9 := by exact_mod_cast hu
  exact ⟨round r, by omega, by omega, rfl⟩

omit [NeZero L] in
private theorem coarse_error (s : ZMod L) :
    |coarse s - (s.val : ℝ) / L| ≤ 1 / 16 := by
  unfold coarse
  obtain ⟨h₁, h₂⟩ := abs_le.mp (abs_sub_round (8 * (s.val : ℝ) / L))
  rw [mul_div_assoc] at h₁ h₂ ⊢
  apply abs_le.mpr
  constructor <;> linarith

theorem offset_eq (s a : ZMod L) : offset s a = carry s a := by
  have hp : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  have hid : (s.val : ℝ) / L + (a.val : ℝ) / L - ((s + a).val : ℝ) / L = carry s a := by
    rw [← add_div, ← sub_div, div_eq_iff hp]
    linarith only [carry_identity s a]
  let x := coarse s + (a.val : ℝ) / L - coarse (s + a)
  obtain ⟨h₁, h₂⟩ := abs_le.mp (coarse_error s)
  obtain ⟨h₃, h₄⟩ := abs_le.mp (coarse_error (s + a))
  obtain ⟨k, hk⟩ : ∃ k : ℤ, carry s a = k := by
    unfold carry
    split
    · exact ⟨1, by norm_num⟩
    · exact ⟨0, by norm_num⟩
  rw [hk] at hid ⊢
  have hz : round (x - (k : ℝ)) = 0 := by
    rw [round_eq_zero_iff, Set.mem_Ico]
    unfold x
    constructor <;> linarith
  rw [round_sub_intCast, sub_eq_zero] at hz
  change (round x : ℝ) = (k : ℝ)
  rw [hz]

/-- The same nearest-bin function is used on t, u and t+u. -/
def probe (w : ℝ) (t : ZMod M) : ℝ := bin ((t.val : ℝ) * w)

def Triple (M : ℕ) (w : ℝ) : Prop :=
  ∀ t u : ZMod M, Near (10 * delta) (probe w (t + u) - probe w t - probe w u)

omit [NeZero M] in
private theorem multiple_frequency {w : ℝ} (hw : Frequency M w) (n : ℕ) :
    Frequency M ((n : ℝ) * w) := by
  obtain ⟨k, hk⟩ := hw
  refine ⟨n * k, ?_⟩
  rw [Int.cast_mul, Int.cast_natCast, ← hk]
  ring

omit [NeZero M] in
private theorem linear_lift (M : ℕ) (w : ℝ) :
    IsLift w (fun t : ZMod M => (t.val : ℝ) * w) := by
  intro t
  exact ⟨0, by simp⟩

theorem triple {w : ℝ} (hw : Frequency M w) : Triple M w := by
  intro t u
  obtain ⟨m, hm⟩ := (linear_lift M w).atNat hw (t.val + u.val)
  rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, Nat.cast_add] at hm
  have he (p : ZMod M) : Near (delta / 2) (probe w p - (p.val : ℝ) * w) := bin_error _
  exact ((((he (t + u)).sub (he t)).sub (he u)).int_shift m).transfer
    (by linarith only [hm]) (by norm_num [delta, mesh])

/-- F at the given external position. Z is the probe of frequency L * wd. -/
def color (wd : ℝ) (s : ZMod L) (t : ZMod M) : ℝ := probe ((s.val : ℝ) * wd) t

/-- T at base position s and offset a, using the actual rounded colors. -/
def translated (wd : ℝ) (s a : ZMod L) (t : ZMod M) : ℝ :=
  color wd (s + a) t - color wd s t + offset s a * probe ((L : ℝ) * wd) t

omit [NeZero L] [NeZero M] in
private theorem twist_error (wd : ℝ) (a b : ZMod L) (t : ZMod M) :
    Near (delta / 2) (carry a b * (probe ((L : ℝ) * wd) t -
      (t.val : ℝ) * (L * wd))) := by
  unfold carry
  split
  · rw [one_mul]
    exact bin_error _
  · exact ⟨0, by rw [zero_mul, Int.cast_zero, sub_zero, abs_zero]; norm_num [delta, mesh]⟩

omit [NeZero M] in
private theorem phase_carry (wd : ℝ) (a b : ZMod L) (t : ZMod M) :
    (t.val : ℝ) * ((a + b).val * wd) + carry a b * (t.val * (L * wd)) =
      t.val * (a.val * wd) + t.val * (b.val * wd) := by
  have hc := congrArg (fun r : ℝ => r * wd * t.val) (carry_identity a b)
  dsimp only at hc
  linarith only [hc]

omit [NeZero M] in
theorem translated_error (wd : ℝ) (s a : ZMod L) (t : ZMod M) :
    Near (3 * delta / 2) (translated wd s a t - (t.val : ℝ) * (a.val * wd)) := by
  have h (x : ZMod L) : Near (delta / 2) (color wd x t -
      (t.val : ℝ) * (x.val * wd)) := bin_error _
  unfold translated
  rw [offset_eq]
  exact (((h (s + a)).sub (h s)).add (twist_error wd s a t)).transfer
    (by linarith only [phase_carry wd s a t]) (by norm_num [delta, mesh])

omit [NeZero M] in
/-- The sum test (F.1). -/
theorem honest_sum (wd : ℝ) (s a b : ZMod L) (t : ZMod M) :
    Near (50 * delta) (translated wd s (a + b) t - translated wd s a t -
      translated wd s b t + carry a b * probe ((L : ℝ) * wd) t) := by
  have h (x : ZMod L) := translated_error wd s x t
  exact ((((h (a + b)).sub (h a)).sub (h b)).add (twist_error wd a b t)).transfer
    (by linarith only [phase_carry wd a b t]) (by norm_num [delta, mesh])

omit [NeZero M] in
/-- The single-shift test, common to (F.2) and (F.3). -/
theorem honest_shift (wd : ℝ) (s a b : ZMod L) (t : ZMod M) :
    Near (50 * delta) (translated wd s (a + b) t - translated wd s a t +
      carry a b * probe ((L : ℝ) * wd) t - probe ((b.val : ℝ) * wd) t) := by
  have h (x : ZMod L) := translated_error wd s x t
  have hb : Near (delta / 2) (probe ((b.val : ℝ) * wd) t -
      (t.val : ℝ) * (b.val * wd)) := bin_error _
  exact ((((h (a + b)).sub (h a)).add (twist_error wd a b t)).sub hb).transfer
    (by linarith only [phase_carry wd a b t]) (by norm_num [delta, mesh])

/-- The derivative test (F.4), including the wrap at the internal period. -/
theorem honest_derivative {wd : ℝ} (hw : Frequency M wd) (hb : (L : ℝ) * |wd| < 1 / 500)
    (s a : ZMod L) (t : ZMod M) :
    Near (1 / 30) (translated wd s a (t + 1) - translated wd s a t) := by
  have h (p : ZMod M) := translated_error wd s a p
  obtain ⟨m, hm⟩ := (linear_lift M _).atNat (multiple_frequency hw a.val) (t.val + 1)
  rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val, Nat.cast_add, Nat.cast_one] at hm
  have ha : Near (1 / 500) ((a.val : ℝ) * wd) := by
    refine ⟨0, ?_⟩
    rw [Int.cast_zero, sub_zero, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast a.val_le) (abs_nonneg wd)).trans hb.le
  exact ((((h (t + 1)).sub (h t)).int_shift m).add ha).transfer
    (by linarith only [hm]) (by norm_num [delta, mesh])

/-- All assertions of the honest external tests at once.
M may be *any* common period of the input frequency. -/
theorem honest_coefficient {E : ℕ} {wd wy : ℝ} (hL : 1 < L) (hE : E < L)
    (hw : Frequency M wd) (hb : (L : ℝ) * |wd| < 1 / 500) (hy : wy = E * wd) :
    (∀ s : ZMod L, ∃ k : ℤ, 0 ≤ k ∧ k ≤ 8 ∧ coarse s = (k : ℝ) / 8) ∧
    (∀ w : ℝ, ∀ t : ZMod M, OnGrid (probe w t)) ∧
    (∀ s : ZMod L, Triple M ((s.val : ℝ) * wd)) ∧
    Triple M ((L : ℝ) * wd) ∧
    ∀ s a b : ZMod L, ∀ t : ZMod M,
      Near (50 * delta) (translated wd s (a + b) t - translated wd s a t -
        translated wd s b t + carry a b * probe ((L : ℝ) * wd) t) ∧
      Near (50 * delta) (translated wd s (a + 1) t - translated wd s a t +
        carry a 1 * probe ((L : ℝ) * wd) t - probe wd t) ∧
      Near (50 * delta) (translated wd s (a + E) t - translated wd s a t +
        carry a (E : ZMod L) * probe ((L : ℝ) * wd) t - probe wy t) ∧
      Near (1 / 30) (translated wd s a (t + 1) - translated wd s a t) := by
  refine ⟨coarse_valid, fun _ _ => bin_grid _, fun s => triple (multiple_frequency hw s.val),
    triple (multiple_frequency hw L), ?_⟩
  intro s a b t
  refine ⟨honest_sum wd s a b t, ?_, ?_, honest_derivative hw hb s a t⟩
  · have h := honest_shift wd s a 1 t
    rw [ZMod.val_one'' (show L ≠ 1 by omega), Nat.cast_one, one_mul] at h
    exact h
  · have h := honest_shift wd s a (E : ZMod L) t
    rw [ZMod.val_natCast_of_lt hE, ← hy] at h
    exact h

end LinearTest.Coefficient
