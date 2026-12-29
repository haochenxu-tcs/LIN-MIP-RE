import LinearTest.HonestGateLemmas
import LinearTest.GateFit

/-!
# Honest product probes in P B.2 and E 3.2

The correction is a frequency on the same period. Its three rounded tables
use the same lifts as the register tables. The identities below include
the perturbation of the two scalar probes multiplied by the integer carries.
-/

noncomputable section
namespace LinearTest.HonestGate
open Valuation (Frequency Charts Reports sumCarry stepCarry)
open Coefficient (Near probe delta mesh)
open Finset Probe
open scoped BigOperators Classical

variable {M : ℕ} {u i j h : ℝ}

/-- Product correction in an actual real representative. -/
def kappa (u i j h : ℝ) (n : ZMod M) : ℝ :=
  h * lift u n - j * lift i n

theorem kappa_frequency (hj : Frequency M j) (hh : Frequency M h)
    (he : h * u = i * j) (n : ZMod M) : Frequency M (kappa u i j h n) := by
  obtain ⟨a, ha⟩ := hj
  obtain ⟨b, hb⟩ := hh
  let m := round ((n.val : ℝ) * u)
  let k := round ((n.val : ℝ) * i)
  refine ⟨a*k-b*m, ?_⟩
  have hs : kappa u i j h n = j*k - h*m := by
    change h * ((n.val : ℝ)*u - m) - j * ((n.val : ℝ)*i - k) = _
    linarith only [congrArg (fun z : ℝ => (n.val : ℝ)*z) he]
  rw [hs, Int.cast_sub, Int.cast_mul, Int.cast_mul, ← ha, ← hb]
  ring

private theorem combine {x y a b : ℝ} (hx : Near a x) (hy : Near b y) :
    Near (a+b) (x-y) := by
  obtain ⟨m,hm⟩ := hx
  obtain ⟨n,hn⟩ := hy
  refine ⟨m-n, ?_⟩
  rw [Int.cast_sub, show x-y-((m:ℝ)-n) = (x-m)-(y-n) by ring]
  exact (abs_sub _ _).trans (add_le_add hm hn)

private theorem enlarge {x y a b : ℝ} (hx : Near a x) (he : x = y) (hle : a ≤ b) :
    Near b y := by
  obtain ⟨m,hm⟩ := hx
  exact ⟨m, he ▸ hm.trans hle⟩

private theorem scale_error (k : ℤ) (hk : |(k : ℝ)| ≤ 2)
    (w : ℝ) (t : ZMod M) :
    Near delta ((k : ℝ) * (probe w t - (t.val : ℝ)*w)) := by
  obtain ⟨m,hm⟩ := Coefficient.bin_error ((t.val : ℝ)*w)
  refine ⟨k*m, ?_⟩
  rw [Int.cast_mul, ← mul_sub, abs_mul]
  exact (mul_le_mul hk hm (abs_nonneg _) (by norm_num)).trans (by linarith)

private theorem compare_sum {a b c : ℝ} {k l : ℤ}
    (hk : |(k : ℝ)| ≤ 2) (hl : |(l : ℝ)| ≤ 2)
    (he : a-b-c = -(k:ℝ)*h + (l:ℝ)*j) (t : ZMod M) :
    Near (10 * delta) (probe a t - probe b t - probe c t -
      (-(k:ℝ)*probe h t + (l:ℝ)*probe j t)) := by
  have err (w : ℝ) : Near (delta/2) (probe w t - (t.val:ℝ)*w) := Coefficient.bin_error _
  have hq := combine (combine (err a) (err b)) (err c)
  have hw := combine (scale_error l hl j t) (scale_error k hk h t)
  exact enlarge (combine hq hw)
    (by linarith only [congrArg (fun z : ℝ => (t.val:ℝ)*z) he]) (by norm_num [delta, mesh])

private theorem compare_step {a b : ℝ} {k l : ℤ}
    (hk : |(k : ℝ)| ≤ 2) (hl : |(l : ℝ)| ≤ 2)
    (he : a-b = -(k:ℝ)*h + (l:ℝ)*j) (t : ZMod M) :
    Near (10 * delta) (probe a t - probe b t -
      (-(k:ℝ)*probe h t + (l:ℝ)*probe j t)) := by
  have err (w : ℝ) : Near (delta/2) (probe w t - (t.val:ℝ)*w) := Coefficient.bin_error _
  have hw := combine (scale_error l hl j t) (scale_error k hk h t)
  exact enlarge (combine (combine (err a) (err b)) hw)
    (by linarith only [congrArg (fun z : ℝ => (t.val:ℝ)*z) he]) (by norm_num [delta, mesh])

private theorem carry_bound {x y z : ℝ} {k : ℤ}
    (hx : |x| ≤ 1/2) (hy : |y| ≤ 1/2) (hz : |z| ≤ 1/2)
    (he : x+y-z = (k:ℝ)) : |(k:ℝ)| ≤ 2 := by
  rw [← he]
  linarith only [abs_sub (x+y) z, abs_add_le x y, hx,hy,hz]


private theorem zero_failure {A B : Type} [Fintype A] [Fintype B]
    {p : A → B → Prop} (hp : ∀ a b, p a b) : (𝔼 a, 𝔼 b, bad (p a b)) ≤ 0 := by
  simp [bad, hp]

private theorem sum_id {n m : ZMod M} {k l : ℤ}
    (hk : sumCarry (charts M u) n m = (k:ℝ))
    (hl : sumCarry (charts M i) n m = (l:ℝ)) :
    kappa u i j h (n+m) - kappa u i j h n - kappa u i j h m =
      -(k:ℝ)*h + (l:ℝ)*j := by
  rw [← hk, ← hl]
  simp only [sumCarry, charts, kappa]
  ring

private theorem step_id {n : ZMod M} {k l : ℤ}
    (hk : stepCarry (charts M u) u n = (k:ℝ))
    (hl : stepCarry (charts M i) i n = (l:ℝ))
    (he : h*u = i*j) :
    kappa u i j h (n+1) - kappa u i j h n =
      -(k:ℝ)*h + (l:ℝ)*j := by
  rw [← hk, ← hl]
  simp only [stepCarry, charts, kappa]
  linarith only [he]

theorem kappa_abs (bj : |j| ≤ 4/1024) (bh : |h| ≤ 4/1024) (n : ZMod M) :
    |kappa u i j h n| ≤ 4/1024 := by
  unfold kappa
  apply (abs_sub _ _).trans
  rw [abs_mul, abs_mul]
  have a := mul_le_mul bh (lift_abs u n) (abs_nonneg _) (by norm_num)
  have b := mul_le_mul bj (lift_abs i n) (abs_nonneg _) (by norm_num)
  linarith only [a,b]

variable [NeZero M]

/-- The Q derivative check includes the wrap at the internal period. -/
theorem product_angle (hj : Frequency M j) (hh : Frequency M h)
    (bj : |j| ≤ 4/1024) (bh : |h| ≤ 4/1024) (he : h*u = i*j) (n t : ZMod M) :
    Near (1/40) (probe (kappa u i j h n) (t+1) - probe (kappa u i j h n) t) := by
  obtain ⟨m,hm⟩ := derivative (kappa_frequency hj hh he n) t
  refine ⟨m, ?_⟩
  have ha := kappa_abs (u := u) (i := i) bj bh n
  have hd : delta ≤ 1/100 := by norm_num [delta,mesh]
  obtain ⟨ha₁,ha₂⟩ := abs_le.mp ha
  obtain ⟨hm₁,hm₂⟩ := abs_le.mp hm
  exact abs_le.mpr ⟨by linarith only [hd,ha₁,hm₁], by linarith only [hd,ha₂,hm₂]⟩

omit [NeZero M] in
/-- All three copies of the probe on all three charts use this grid value. -/
theorem kappa_grid (u i j h : ℝ) (n t : ZMod M) :
    Coefficient.OnGrid (probe (kappa u i j h n) t) := Coefficient.bin_grid _

/-- All product tests pass for the stated rounded wires on any common period. -/
theorem product_explicit (hu : Frequency M u) (hi : Frequency M i)
    (hj : Frequency M j) (hh : Frequency M h)
    (bu : |u| ≤ 4/1024) (bi : |i| ≤ 4/1024) (bj : |j| ≤ 4/1024) (bh : |h| ≤ 4/1024)
    (he : h*u = i*j) :
    GateFit.ProductTest 0 (wire M u) (wire M i) (wire M j) (wire M h)
      (reports M u i) (tables M (kappa u i j h)) := by
  have hq := tripleTest (kappa_frequency hj hh he)
  refine ⟨hq, hq, hq, rounding hu hi, ?_, ?_, ?_⟩
  · apply zero_failure
    intro p t
    have hc := sum_exact hu p.1 p.2
    have hd := sum_exact hi p.1 p.2
    exact compare_sum
      (carry_bound (lift_abs u p.1) (lift_abs u p.2) (lift_abs u (p.1+p.2)) hc)
      (carry_bound (lift_abs i p.1) (lift_abs i p.2) (lift_abs i (p.1+p.2)) hd)
      (sum_id (h := h) (j := j) hc hd) t
  · apply zero_failure
    intro n t
    have hc := step_exact hu n
    have hd := step_exact hi n
    exact compare_step
      (carry_bound (lift_abs u n) (bu.trans (by norm_num)) (lift_abs u (n+1)) hc)
      (carry_bound (lift_abs i n) (bi.trans (by norm_num)) (lift_abs i (n+1)) hd)
      (step_id hc hd he) t
  · exact zero_failure (product_angle hj hh bj bh he)

/-- The existential form used in the gate system. -/
theorem product (hu : Frequency M u) (hi : Frequency M i)
    (hj : Frequency M j) (hh : Frequency M h)
    (bu : |u| ≤ 4/1024) (bi : |i| ≤ 4/1024) (bj : |j| ≤ 4/1024) (bh : |h| ≤ 4/1024)
    (he : h*u = i*j) :
    ∃ B Q, GateFit.ProductTest 0 (wire M u) (wire M i) (wire M j) (wire M h) B Q :=
  ⟨_, _, product_explicit hu hi hj hh bu bi bj bh he⟩

end LinearTest.HonestGate
