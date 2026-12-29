import Recovery.AlgebraStrip
import Mathlib.Tactic.LinearCombination
import LinearTest.InternalPowerBounds

/-! # Uniform control on a corner of large trace

The argument consumes both conclusions of the finite power estimate,
with the same power throughout. The exceptional corner is independent
of the projection subsequently tested. -/
noncomputable section
namespace LinearTest.Internal.Improvement
open Matrix Center
open scoped Matrix
attribute [local instance] Matrix.frobeniusNormedAddCommGroup

variable {n J : Type} [Fintype n] [DecidableEq n] [Fintype J] [Nonempty J]

theorem delta_sq (A B : Matrix n n ℂ) :
    delta A B ^ 2 = ‖A-B‖^2 / Fintype.card n := by
  rw [delta,div_pow,Real.sq_sqrt (Nat.cast_nonneg _)]

theorem delta_quadratic (H : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) :
    Quadratic fun A => delta A (H A) ^ 2 := by
  refine ⟨by simp [delta],fun A B => ?_⟩
  simp only [delta_sq,HS.sq_trace,map_add,map_sub,conjTranspose_sub,conjTranspose_add,
    Matrix.add_mul,Matrix.sub_mul,Matrix.mul_add,Matrix.mul_sub,
    trace_add,trace_sub,Complex.add_re,Complex.sub_re]
  ring

theorem energy_quadratic (v : J → unitaryGroup n ℂ) : Quadratic (normalizedEnergy v) := by
  refine ⟨by simp [normalizedEnergy_eq,Cheeger.energy],fun A B => ?_⟩
  simp only [normalizedEnergy_eq,Cheeger.energy,map_add,map_sub,conjTranspose_sub,
    conjTranspose_add,Matrix.add_mul,Matrix.sub_mul,Matrix.mul_add,Matrix.mul_sub,
    trace_add,trace_sub,Complex.add_re,Complex.sub_re]
  ring

def excess (v : J → unitaryGroup n ℂ) (a : ℕ) (κ : ℝ) (A : Matrix n n ℂ) :=
  κ * delta A ((lazyMatrix v ^ a) A) ^ 2 - 2 * normalizedEnergy v A

theorem excess_quadratic (v : J → unitaryGroup n ℂ) (a : ℕ) (κ : ℝ) :
    Quadratic (excess v a κ) := by
  have hd := delta_quadratic (lazyMatrix v ^ a)
  have he := energy_quadratic v
  refine ⟨by simp [excess,delta,he.1],fun A B => ?_⟩
  simp only [excess]
  linear_combination κ * hd.2 A B - 2 * he.2 A B

variable {v : J → unitaryGroup n ℂ} {a : ℕ} {κ β : ℝ}

theorem excess_bound (hp : PowerBounds v a κ β) (hk : 0 < κ)
    (A : Matrix n n ℂ) (ha : OpBound A 1) :
    excess v a κ A ≤ 2 * κ * β^2 := by
  have hd := (hp A ha).1
  have hn : 0 ≤ delta A ((lazyMatrix v ^ a) A) := by unfold delta;positivity
  let x := Real.sqrt (normalizedEnergy v A) / Real.sqrt κ
  have he : κ * x^2 = normalizedEnergy v A := by
    unfold x
    rw [div_pow,Real.sq_sqrt (normalizedEnergy_nonneg _ _),Real.sq_sqrt hk.le,
      mul_div_cancel₀ _ hk.ne']
  have hh : delta A ((lazyMatrix v ^ a) A) ^ 2 ≤ 2*x^2 + 2*β^2 :=
    (pow_le_pow_left₀ hn hd 2).trans (by change (x+β)^2 ≤ _; nlinarith [sq_nonneg (x-β)])
  unfold excess
  linarith only [mul_le_mul_of_nonneg_left hh hk.le,he]

def allowance (κ β : ℝ) : ℝ := 128 * Real.sqrt β + (4*κ+1) * β

theorem allowance_pos (hk : 0 < κ) (hb : 0 < β) : 0 < allowance κ β := by
  unfold allowance
  positivity

theorem allowance_bounds (hk : 0 < κ) (hb : 0 < β) :
    let α := allowance κ β
    2 * κ * β^2 ≤ α * (α/2) ∧ β^2 ≤ α^2/64 * (α/2) := by
  intro α
  have hβ : β ≤ α := by
    unfold α allowance
    nlinarith only [mul_pos hk hb,Real.sqrt_nonneg β]
  have hκ : 4 * κ * β ≤ α := by
    unfold α allowance
    linarith only [hb,Real.sqrt_nonneg β]
  have hα : 128 * β ≤ α^2 := by
    have h : 128 * Real.sqrt β ≤ α :=
      le_add_of_nonneg_right (by positivity)
    have h2 := pow_le_pow_left₀ (by positivity) h 2
    rw [mul_pow,Real.sq_sqrt hb.le] at h2
    linarith only [h2,hb]
  exact ⟨by linarith only [mul_le_mul hκ hβ hb.le (allowance_pos hk hb).le],
    by linarith only [mul_le_mul hα hβ hb.le (sq_nonneg α)]⟩

theorem large_corner (hp : PowerBounds v a κ β) (hk : 0 < κ) (hb : 0 < β) :
    let α := allowance κ β
    ∃ R : Matrix n n ℂ, Projection R ∧ mass (1-R) ≤ α ∧
      ∀ P, Projection P → P*R=P →
        κ * delta P ((lazyMatrix v ^ a) P) ^ 2 ≤ 2 * normalizedEnergy v P + α * mass P
        ∧ normalizedEnergy v ((lazyMatrix v ^ a) P) ≤ α^2/64 * mass P := by
  intro α
  have hα := allowance_pos hk hb
  obtain ⟨h1,h2⟩ := allowance_bounds hk hb
  obtain ⟨S,hs,_,hsm,hsb⟩ := strip Projection.one (excess_quadratic v a κ)
    (excess_bound hp hk) α
  let H := lazyMatrix v ^ a
  have hq : Quadratic (fun A => normalizedEnergy v (H A)) :=
    ⟨by dsimp only;rw [map_zero,(energy_quadratic v).1],
     fun A B => by dsimp only;rw [map_add,map_sub,(energy_quadratic v).2]⟩
  obtain ⟨R,hr,hrs,hrm,hrb⟩ := strip hs hq (fun A ha => (hp A ha).2) (α^2/64)
  refine ⟨R,hr,?_,fun P hP hpr => ⟨?_,hrb P hP hpr⟩⟩
  · rw [mass_sub]
    have hu := (mul_le_mul_iff_of_pos_left hα).mp (hsm.trans h1)
    have hv := (mul_le_mul_iff_of_pos_left (by positivity : 0 < α^2/64)).mp (hrm.trans h2)
    change mass (1 : Matrix n n ℂ) - mass S ≤ α / 2 at hu
    change mass S - mass R ≤ α / 2 at hv
    linarith only [hu,hv]
  · have he := hsb P hP (Projection.trans hpr hrs)
    unfold excess at he
    linarith only [he]

end LinearTest.Internal.Improvement
