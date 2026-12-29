import CarryProbe

/-!
# A uniform quantitative form of digit recovery

A bad symbol digit forces a failed exact comparison whenever both uniform
endpoints are good. Thus a factor two suffices to pass from a comparison
failure probability to a digit error under *any* marginal.
-/

noncomputable section
namespace PZK.Carry
open LinearTest LinearTest.Probe Finset
open scoped BigOperators Classical

def threshold : ℝ := 1 / 10^16
theorem threshold_pos : 0 < threshold := by norm_num [threshold]
theorem threshold_small : q threshold ≤ 1 / 10^6 := by
  have he : threshold = ((1:ℝ) / 10^8)^2 := by norm_num [threshold]
  rw [q, he, Real.sqrt_sq (by norm_num)]
  norm_num [Coefficient.delta, Coefficient.mesh]

variable {L M : ℕ} [NeZero L] [NeZero M] {ξ : ℝ}
variable {Ω : Type*} [Fintype Ω]
variable (Z : ZMod L → ZMod M → ℝ) (U R : ZMod M → ℝ)
variable (z : ZMod L → ℝ) (d D : ℝ)

private theorem bad_digit (a c : ZMod L) (hD : D = L * d) :
    miss (z c = d * c.val) ≤
      miss (z a + z c = z (a+c) + carry a c * D) +
      miss (z a = d * a.val) + miss (z (a+c) = d * (a+c).val) := by
  have hz (i : ZMod L) : z i = d * i.val ↔ offset z D i = 0 := by
    have hn : (L : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne L
    rw [offset,hD,mul_div_cancel_left₀ _ hn,sub_eq_zero,mul_comm]
  have h₁ := miss_nonneg (z a + z c = z (a+c) + carry a c * D)
  have h₂ := miss_nonneg (z a = d * a.val)
  have h₃ := miss_nonneg (z (a+c) = d * (a+c).val)
  by_cases he : z c = d * c.val
  · rw [miss, if_pos he]
    exact add_nonneg (add_nonneg h₁ h₂) h₃
  rw [miss, if_neg he]
  by_contra! h
  have hs := (addition_iff z D a c).mp
    (miss_lt (P := z a + z c = z (a+c) + carry a c * D) (by linarith))
  have ha := (hz a).mp (miss_lt (by linarith))
  have hb := (hz (a+c)).mp (miss_lt (by linarith))
  rw [ha,hb,zero_add] at hs
  exact he ((hz c).mpr hs)

theorem concentrated_marginal (c : Ω → ZMod L) (hD : D = L * d)
    (hu : digitError z d id ≤ 1 / 4) :
    digitError z d c ≤ 2 * addError z D c := by
  unfold digitError addError
  rw [mul_expect]
  apply expect_le_expect
  intro w _
  let a := c w
  have h := expect_le_expect (s := univ) fun i _ => bad_digit z d D i a hD
  have hshift : (𝔼 i, miss (z (i+a) = d * (i+a).val)) = digitError z d id :=
    Fintype.expect_equiv (Equiv.addRight a) _ _ (fun _ => rfl)
  rw [Fintype.expect_const, expect_add_distrib, expect_add_distrib, hshift] at h
  have hr : (𝔼 i, miss (z i = d * i.val)) = digitError z d id := rfl
  rw [hr] at h
  by_cases he : z a = d * a.val
  · rw [miss, if_pos he]
    exact mul_nonneg (by norm_num) (expect_nonneg fun _ _ => miss_nonneg _)
  · rw [miss, if_neg he] at h ⊢
    change 1 ≤ 2 * (𝔼 i, miss (z i + z a = z (i+a) + carry i a * D))
    linarith only [hu,h]

variable [Nonempty Ω]

/-- The two uniform tests recover the true radix, and both the uniform
and the arbitrary symbol marginals have digit error below 1/1000. -/
theorem from_probes (c : Ω → ZMod L)
    (hU : Fit ξ U d) (hR : Fit ξ R D) (hξ : 0 < ξ) (hsmall : q ξ ≤ 1 / 10^6)
    (hf : fitError ξ Z z id ≤ 1 / 10000) (hc : fitError ξ Z z c ≤ 1 / 10000)
    (ha : addProbeError Z R id ≤ ξ / 10000) (hb : addProbeError Z R c ≤ ξ / 10000)
    (hi : incProbeError Z U R ≤ ξ / 10000) :
    D = L * d ∧ digitError z d id ≤ 1 / 1000 ∧ digitError z d c ≤ 1 / 1000 := by
  have ratio (x : ℝ) (hx : x ≤ ξ / 10000) : x / ξ ≤ 1 / 10000 :=
    (div_le_iff₀ hξ).mpr (by linarith)
  have hu : addError z D id ≤ 4 / 10000 :=
    (addError_bound Z R z D id hξ hsmall hR).trans (by linarith only [hf, ratio _ ha])
  have hd : incError z d D ≤ 4 / 10000 :=
    (incError_bound Z U R z d D hξ hsmall hU hR).trans (by linarith only [hf, ratio _ hi])
  have hw : addError z D c ≤ 4 / 10000 :=
    (addError_bound Z R z D c hξ hsmall hR).trans (by linarith only [hf,hc,ratio _ hb])
  obtain ⟨hD,h₀,_⟩ := recovery z d D c (by norm_num) hu hd
  exact ⟨hD,h₀.trans (by norm_num), (concentrated_marginal z d D c hD
    (h₀.trans (by norm_num))).trans (by linarith only [hw])⟩

end PZK.Carry
