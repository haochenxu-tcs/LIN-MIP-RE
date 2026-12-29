import Recovery.AlgebraExceptional
import Recovery.AlgebraSpectral

/-! # The projection improvement estimate

This proves the conclusion of Alekseev–Liu–Thom, Theorem 2.4 for
approximate representations of the presented group with property (T).
The finite result uses only the two uniform power estimates. The family
of large corners is chosen before the projection P is specified.
-/
noncomputable section
namespace LinearTest.Internal
open Matrix Filter
open scoped Matrix Topology
attribute [local instance] Matrix.frobeniusNormedAddCommGroup

variable {n J : Type} [Fintype n] [DecidableEq n] [Fintype J] [Nonempty J]

namespace Improvement

theorem mass_gap {P Q : Matrix n n ℂ} (hp : Projection P) (hq : Projection Q) :
    |mass P - mass Q| ≤ delta P Q ^ 2 := by
  rw [delta_sq,mass,mass,← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card n))]
  exact div_le_div_of_nonneg_right (hp.trace_gap hq) (Nat.cast_nonneg _)

theorem round_power (v : J → unitaryGroup n ℂ) (a : ℕ)
    {P : Matrix n n ℂ} (hp : Projection P) {α : ℝ} (ha : 0 < α) :
    ∃ Q, Projection Q ∧ delta P Q ^ 2 ≤ 9 * delta P ((lazyMatrix v ^ a) P) ^ 2 ∧
      α * normalizedEnergy v Q ≤ 36 * normalizedEnergy v ((lazyMatrix v ^ a) P)
        + α^2/4 * mass P := by
  obtain ⟨Q,hq,hd,he⟩ := round_projection (lazy_channel v)
    ((power_channel v a).positive P hp.pos) hp ha
  refine ⟨Q,hq,?_,?_⟩
  · rw [delta_sq,delta_sq,norm_sub_rev P Q,norm_sub_rev P,← mul_div_assoc]
    exact div_le_div_of_nonneg_right hd (Nat.cast_nonneg _)
  · rw [(power_channel v a).trace] at he
    rw [normalizedEnergy_eq,normalizedEnergy_eq,mass,← mul_div_assoc,
      ← mul_div_assoc,← mul_div_assoc,← add_div]
    exact div_le_div_of_nonneg_right he (Nat.cast_nonneg _)

def Improved (v : J → unitaryGroup n ℂ) (κ α : ℝ) (R : Matrix n n ℂ) : Prop :=
  Projection R ∧ mass (1-R) ≤ α ∧
    ∀ P, Projection P → P*R=P → normalizedEnergy v P ≤ κ * mass P / 64 →
    ∃ Q, Projection Q ∧ κ * delta P Q ^ 2 ≤ 36 * normalizedEnergy v P ∧
      mass P / 3 ≤ mass Q ∧ mass Q ≤ 5/3 * mass P ∧
      normalizedEnergy v Q ≤ α * mass P

end Improvement

open Improvement

theorem PowerBounds.improve {v : J → unitaryGroup n ℂ} {a : ℕ} {κ β : ℝ}
    (h : PowerBounds v a κ β) (hk : 0 < κ) (hb : 0 < β) :
    ∃ R, Improved v κ (allowance κ β) R := by
  let α := allowance κ β
  have ha : 0 < α := allowance_pos hk hb
  obtain ⟨R,hr,hm,hbnd⟩ := large_corner h hk hb
  refine ⟨R,hr,hm,fun P hp hpr hsmall => ?_⟩
  have hn := hp.mass_nonneg
  have hn' := normalizedEnergy_nonneg v P
  by_cases hlow : normalizedEnergy v P ≤ α * mass P
  · exact ⟨P,hp,by simp [delta];linarith only [hn'],by linarith only [hn],
      by linarith only [hn],hlow⟩
  obtain ⟨hd,he⟩ := hbnd P hp hpr
  obtain ⟨Q,hq,hd',he'⟩ := round_power v a hp ha
  have hdq : κ * delta P Q ^ 2 ≤ 36 * normalizedEnergy v P := by
    change _ ≤ 2 * normalizedEnergy v P + α * mass P at hd
    linarith only [hd,hlow,mul_le_mul_of_nonneg_left hd' hk.le,hn']
  have hgap : |mass P - mass Q| ≤ 9/16 * mass P := by
    refine (mass_gap hp hq).trans ?_
    apply (mul_le_mul_iff_of_pos_left hk).mp
    linarith only [hdq,hsmall]
  obtain ⟨h1,h2⟩ := abs_le.mp hgap
  refine ⟨Q,hq,hdq,by linarith only [h2,hn],by linarith only [h1,hn],?_⟩
  change normalizedEnergy v Q ≤ α * mass P
  apply (mul_le_mul_iff_of_pos_left ha).mp
  change _ ≤ α^2/64 * mass P at he
  linarith only [he,he',mul_nonneg (sq_nonneg α) hn]

variable {X : ℕ → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    {U : Ultrafilter ℕ} {u : J → ∀ i, unitaryGroup (X i) ℂ} {P : Equations J}

theorem Solves.improvement (h : Solves (U : Filter ℕ) u P)
    (hu : (U : Filter ℕ) ≤ atTop) (hT : RelativeT.Property (Presented P) ⊤) :
    ∃ (κ : ℝ) (α : ℕ → ℝ) (R : ∀ i, Matrix (X i) (X i) ℂ),
      0 < κ ∧ (∀ i, 0 < α i) ∧ Tendsto α (U : Filter ℕ) (𝓝 0) ∧
      ∀ i, Improved (fun j => u j i) κ (α i) (R i) := by
  obtain ⟨κ,L,hk,hL,hb⟩ := h.power_bounds hu hT
  obtain ⟨β,hβ,hβlim,hp⟩ := hb L hL (Eventually.of_forall fun _ => le_rfl)
  choose R hR using fun i => (hp i).improve hk (hβ i)
  refine ⟨κ,fun i => allowance κ (β i),R,hk,fun i => allowance_pos hk (hβ i),?_,hR⟩
  simpa only [allowance,Real.sqrt_zero,mul_zero,add_zero] using
    (hβlim.sqrt.const_mul (128:ℝ)).add (hβlim.const_mul (4*κ+1))

end LinearTest.Internal
