import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.Sequences
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The pruning estimates in §4.2 of the parity manuscript

The input at the level of the limiting incidence space is the walk estimate
(H1), the two link probability estimates and the deletion witness counts. We
derive (H2) and (H3), prove the no-crossing consequence of (H4) and transfer
it to a sequence of finite lists of deletion prefixes. The extraction argument
requires the estimates only on convergent subsequences of prefix masses.

This module does not construct the incidence space or the orbit deletion lists.
-/

namespace LinearTest.Pruning
open Filter
open scoped Topology RealInnerProductSpace

variable {q l g p v e b r : ℝ}

/-- (H2) and (H3). Here v and e are the two deletion thresholds, b and r
are the deleted vertex and directly deleted edge masses, g is the link
bound and l is the walk bound off the invariant subspace. -/
structure PrefixBounds (q l g p v e b r : ℝ) : Prop where
  vertex : v * b ≤ q * b ^ 2 + l * b + r
  edge : e * r ≤ (2 * q * (b + r) + 4 * l + g) * Real.sqrt (b * r) +
    (4 * v + 4 / p + 2 * g) * r

/-- (H4) with its positivity requirements. -/
structure Thresholds (l g p v e : ℝ) : Prop where
  vertex_pos : 0 < v
  edge_pos : 0 < e
  edge_loss : 4 * v + 4 / p + 2 * g < e / 4
  cross_loss : 4 * l + g < e * Real.sqrt v / 20
  vertex_loss : l < v / 4

section Walk

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem sq_sum (a d : ℝ) : (a + d) ^ 2 ≤ 2 * (a ^ 2 + d ^ 2) := by
  linarith only [sq_nonneg (a-d)]

private theorem scaled_norm {x : E} (hx : ‖x‖ ^ 2 ≤ r) (hb : 0 ≤ b) :
    ‖Real.sqrt b • x‖ ^ 2 ≤ b * r := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg b), mul_pow,
    Real.sq_sqrt hb]
  exact mul_le_mul_of_nonneg_left hx hb

/-- The bilinear estimate on p. 13. Instead of the fourth-root scale in
the printed proof use its scalar multiple h = √b x + √r y. The assumptions
on the two correlations follow from a symmetric nonnegative walk kernel.
Here x is the local deleted edge density and y the removed vertex indicator. -/
theorem cross_term (M : E →ₗ[ℝ] E) (L : E →ₗ[ℝ] ℝ) (x y : E)
    (hq : 0 ≤ q) (hl : 0 ≤ l)
    (hr : L x = r) (hb : L y = b) (hx : ‖x‖ ^ 2 ≤ r) (hy : ‖y‖ ^ 2 ≤ b)
    (hxx : 0 ≤ ⟪x, M x⟫) (hyy : 0 ≤ ⟪y, M y⟫) (hs : ⟪y, M x⟫ = ⟪x, M y⟫)
    (h1 : let h := Real.sqrt b • x + Real.sqrt r • y
          ⟪h, M h⟫ ≤ q * (L h) ^ 2 + l * ‖h‖ ^ 2) :
    2 * ⟪x, M y⟫ ≤ (2 * q * (b + r) + 4 * l) * Real.sqrt (b * r) := by
  have hbr := (sq_nonneg ‖y‖).trans hy
  have hrr := (sq_nonneg ‖x‖).trans hx
  rcases hbr.eq_or_lt with h | hb'
  · have hz : y = 0 := norm_eq_zero.mp (by nlinarith only [hy, norm_nonneg y, h])
    simp [hz, ← h]
  rcases hrr.eq_or_lt with h | hr'
  · have hz : x = 0 := norm_eq_zero.mp (by nlinarith only [hx, norm_nonneg x, h])
    simp [hz, ← h]
  let h := Real.sqrt b • x + Real.sqrt r • y
  have hn : ‖h‖ ^ 2 ≤ 4 * (b * r) := by
    apply (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
    apply (sq_sum _ _).trans
    linarith only [scaled_norm hx hb'.le, scaled_norm hy hr'.le]
  have hm : (L h) ^ 2 ≤ 2 * (b + r) * (b * r) := by
    simp only [h, map_add, map_smul, hr, hb, smul_eq_mul]
    apply (sq_sum _ _).trans
    rw [mul_pow, mul_pow, Real.sq_sqrt hb'.le, Real.sq_sqrt hr'.le]
    exact le_of_eq (by ring)
  have he : 2 * ⟪x, M y⟫ * Real.sqrt (b*r) ≤ ⟪h, M h⟫ := by
    simp only [h, map_add, map_smul, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, hs, Real.sqrt_mul hb'.le]
    linarith only [mul_nonneg (sq_nonneg (Real.sqrt b)) hxx,
      mul_nonneg (sq_nonneg (Real.sqrt r)) hyy]
  apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr (mul_pos hb' hr'))
  rw [mul_assoc _ (Real.sqrt _) _, ← pow_two, Real.sq_sqrt (mul_pos hb' hr').le]
  apply (he.trans h1).trans
  linarith only [mul_le_mul_of_nonneg_left hm hq, mul_le_mul_of_nonneg_left hn hl]

/-- Assemble the two prefix inequalities from the two deletion witness
bounds, the link estimates, the second moment bound and (H1) on y and h.
Here z is the probability that a deleted edge faces a removed vertex and
w is the probability that two adjacent prescribed edges are both directly
removed, for a uniformly ordered triangle. -/
theorem prefix_bounds (M : E →ₗ[ℝ] E) (L : E →ₗ[ℝ] ℝ) (x y : E)
    (hq : 0 ≤ q) (hl : 0 ≤ l)
    (hr : L x = r) (hb : L y = b) (hx : ‖x‖ ^ 2 ≤ r) (hy : ‖y‖ ^ 2 ≤ b)
    (hxx : 0 ≤ ⟪x, M x⟫) (hyy : 0 ≤ ⟪y, M y⟫) (hs : ⟪y, M x⟫ = ⟪x, M y⟫)
    (h1 : let h := Real.sqrt b • x + Real.sqrt r • y
          ⟪h, M h⟫ ≤ q * (L h) ^ 2 + l * ‖h‖ ^ 2)
    (h1y : ⟪y, M y⟫ ≤ q * (L y) ^ 2 + l * ‖y‖ ^ 2)
    (hcap : ‖x‖ ^ 2 ≤ (v + 1 / p) * r)
    {z w : ℝ} (hv : v * b ≤ r + ⟪y, M y⟫) (he : e * r ≤ z + 2 * w)
    (hz : z ≤ 2 * ⟪x, M y⟫ + g * Real.sqrt (b * r))
    (hw : w ≤ 2 * ‖x‖ ^ 2 + g * r) :
    PrefixBounds q l g p v e b r := by
  constructor
  · rw [hb] at h1y
    linarith only [hv, h1y, mul_le_mul_of_nonneg_left hy hl]
  · have hc := cross_term M L x y hq hl hr hb hx hy hxx hyy hs h1
    rw [show (4 : ℝ) / p = 4 * (1 / p) by ring]
    linarith only [he, hz, hw, hc, hcap]

end Walk

/-- Choose the first crossing level *after* fixing the mass parameter q. -/
theorem choose_level (h4 : Thresholds l g p v e) (hq : 0 < q) {ε : ℝ} (hε : 0 < ε) :
    ∃ a, 0 < a ∧ a < ε ∧ q * a < v / 4 ∧ 2 * q * a < e * Real.sqrt v / 20 := by
  have hv := h4.vertex_pos
  have he := h4.edge_pos
  have h : 0 < min ε (min (v / 4 / q) (e * Real.sqrt v / 20 / (2 * q))) := by
    exact lt_min hε (lt_min (by positivity) (by positivity))
  obtain ⟨a, ha, ha'⟩ := exists_between h
  obtain ⟨haε, ha''⟩ := lt_min_iff.mp ha'
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp ha''
  exact ⟨a, ha, haε, (lt_div_iff₀' hq).mp h₁, (lt_div_iff₀' (by positivity)).mp h₂⟩

/-- No positive limiting prefix can be this small. In particular the zero
edge-mass case does not require any division by either prefix mass. -/
theorem no_crossing (h4 : Thresholds l g p v e) (hq : 0 ≤ q)
    (hb : 0 ≤ b) (hr : 0 ≤ r) (hp : PrefixBounds q l g p v e b r)
    (hv : q * (b + r) ≤ v / 4) (he : 2 * q * (b + r) ≤ e * Real.sqrt v / 20) :
    b + r = 0 := by
  have hq' : q * b ≤ v / 4 := (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hr) hq).trans hv
  have hbr : v * b ≤ 2 * r := by
    linarith only [hp.vertex, mul_le_mul_of_nonneg_right hq' hb,
      mul_le_mul_of_nonneg_right h4.vertex_loss.le hb]
  have hD : 2 * q * (b+r) + 4 * l + g ≤ e * Real.sqrt v / 10 := by
    linarith only [h4.cross_loss, he]
  have hedge : 3 * e / 4 * r ≤ e * Real.sqrt v / 10 * Real.sqrt (b*r) := by
    linarith only [hp.edge, mul_le_mul_of_nonneg_right h4.edge_loss.le hr,
      mul_le_mul_of_nonneg_right hD (Real.sqrt_nonneg (b*r))]
  have hroot : Real.sqrt v * Real.sqrt (b * r) ≤ 2 * r := by
    rw [← Real.sqrt_mul h4.vertex_pos.le]
    exact Real.sqrt_le_iff.mpr ⟨by positivity, by
      linarith only [mul_le_mul_of_nonneg_right hbr hr, sq_nonneg r]⟩
  have hr0 : r = 0 := by
    have her : e * r ≤ 0 := by
      linarith only [hedge, mul_le_mul_of_nonneg_left hroot h4.edge_pos.le]
    exact le_antisymm (nonpos_of_mul_nonpos_right her h4.edge_pos) hr
  have hb0 : b = 0 := by
    have hvb : v * b ≤ 0 := by linarith only [hbr, hr0]
    exact le_antisymm (nonpos_of_mul_nonpos_right hvb h4.vertex_pos) hb
  rw [hr0, hb0, zero_add]

/-- A trajectory starting at zero that reaches a positive threshold has
a prefix between the threshold and the threshold plus its maximal step. -/
theorem first_crossing (X : ℕ → ℝ) {k : ℕ} {a δ : ℝ} (ha : 0 < a)
    (h₀ : X 0 = 0) (hs : ∀ i < k, X (i+1) ≤ X i + δ) (hk : a ≤ X k) :
    ∃ i ≤ k, a ≤ X i ∧ X i ≤ a + δ := by
  classical
  have h : ∃ i, a ≤ X i := ⟨k, hk⟩
  refine ⟨Nat.find h, Nat.find_min' h hk, Nat.find_spec h, ?_⟩
  have hn : 0 < Nat.find h := (Nat.find_pos h).mpr (by rw [h₀]; exact ha.not_le)
  have hm : X (Nat.find h - 1) < a :=
    lt_of_not_ge (Nat.find_min h (Nat.sub_lt hn (by decide : 0 < 1)))
  have hk' := Nat.find_min' h hk
  have h' := hs (Nat.find h - 1) (by omega)
  rw [Nat.sub_add_cancel hn] at h'
  exact h'.trans (add_le_add_right hm.le δ)

/-- Transfer of limiting (H2) and (H3) to the vanishing of the total
deleted mass. The number of steps and step bound may depend on n. B and R
record the two masses after j steps of the nth finite process. The limiting
hypothesis is needed only when both masses have actual limits. In particular
neither a finite-size error rate nor a simultaneous choice of orbit lists
over different n is required. -/
theorem vanishing (h4 : Thresholds l g p v e) (hq : 0 < q)
    (B R : ℕ → ℕ → ℝ) (K : ℕ → ℕ) {δ : ℕ → ℝ}
    (hB : ∀ n i, i ≤ K n → B n i ∈ Set.Icc 0 1)
    (hR : ∀ n i, i ≤ K n → 0 ≤ R n i)
    (h₀ : ∀ n, B n 0 + R n 0 = 0)
    (hs : ∀ n i, i < K n → B n (i+1) + R n (i+1) ≤ B n i + R n i + δ n)
    (hδ : Tendsto δ atTop (𝓝 0))
    (hlim : ∀ (φ j : ℕ → ℕ), StrictMono φ → (∀ n, j n ≤ K (φ n)) →
      ∀ b r : ℝ, Tendsto (fun n => B (φ n) (j n)) atTop (𝓝 b) →
        Tendsto (fun n => R (φ n) (j n)) atTop (𝓝 r) → PrefixBounds q l g p v e b r) :
    Tendsto (fun n => B n (K n) + R n (K n)) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · exact fun a ha => Eventually.of_forall fun n =>
      ha.trans_le (add_nonneg (hB n _ le_rfl).1 (hR n _ le_rfl))
  intro ε hε
  by_contra hbad
  obtain ⟨φ, hφ, hφ'⟩ := extraction_of_frequently_atTop (not_eventually.mp hbad)
  obtain ⟨a, ha, haε, hv, he⟩ := choose_level h4 hq hε
  choose j hj hj₀ hj₁ using fun n => first_crossing (fun i => B (φ n) i + R (φ n) i)
    ha (h₀ (φ n)) (hs (φ n)) (haε.le.trans (le_of_not_gt (hφ' n)))
  have ht : Tendsto (fun n => B (φ n) (j n) + R (φ n) (j n)) atTop (𝓝 a) := by
    have hs' : Tendsto (fun n => a + δ (φ n)) atTop (𝓝 (a + 0)) :=
      tendsto_const_nhds.add (hδ.comp hφ.tendsto_atTop)
    rw [add_zero] at hs'
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs' hj₀ hj₁
  obtain ⟨b, hb, ψ, hψ, hb'⟩ := isCompact_Icc.tendsto_subseq
    (x := fun n => B (φ n) (j n)) (fun n => hB _ _ (hj n))
  have hr : Tendsto (fun n => R (φ (ψ n)) (j (ψ n))) atTop (𝓝 (a-b)) := by
    simpa only [Function.comp_apply, add_sub_cancel_left] using (ht.comp hψ.tendsto_atTop).sub hb'
  have hr' : 0 ≤ a-b :=
    ge_of_tendsto hr (Eventually.of_forall fun n => hR _ _ (hj (ψ n)))
  have H := hlim (φ ∘ ψ) (j ∘ ψ) (hφ.comp hψ) (fun n => hj (ψ n)) _ _ hb' hr
  have hs' : b + (a - b) = a := by ring
  have hz := no_crossing h4 hq.le hb.1 hr' H (by rw [hs']; exact hv.le) (by rw [hs']; exact he.le)
  exact ha.ne (hz.symm.trans hs')


section Parameters

/-- All these numerical requirements on the field size are independent of q.
The last two are the minimum distance estimates on a surviving edge and
the surviving star, respectively. -/
def Feasible (m : ℕ) (ξ v e p : ℝ) : Prop :=
  let γ := 1 / Real.sqrt p
  let β := (γ + e + e^2) / (1-e)
  γ < 1/2 ∧ Thresholds (γ / (1-γ)) γ p v e ∧
  β < 1/16 ∧ 2 * (β / (1-β)) + β < ξ / 256 ∧
  1/2 < 1 - 1 / (p * (1-e)) ∧
  1/2 < 1 - (5 * (m : ℝ) + 1) / (p * (1-v-e))

/-- The surviving-link estimates from (H5) and the parameter order below
(H7), assuming the original link parameter is smaller than the edge cutoff. -/
theorem beta_small {ξ : ℝ} (he : 0 < e) (he' : e < 1 / 1000) (hξ : e < ξ / 10^5)
    (hg : 0 ≤ g) (hg' : g < e) :
    let β := (g + e + e^2) / (1-e)
    β < 1/16 ∧ 2 * (β / (1-β)) + β < ξ / 256 := by
  intro β
  have h₀ : 0 < 1 - e := by linarith
  have hp : 0 ≤ β := div_nonneg (by positivity) h₀.le
  have hb : β < 4 * e := by
    apply (div_lt_iff₀ h₀).mpr
    linarith only [mul_lt_mul_of_pos_left he' he, hg', he]
  have hb' : β < 1 / 16 := by linarith
  have hℓ : β / (1 - β) ≤ 2 * β := by
    apply (div_le_iff₀ (by linarith : 0 < 1 - β)).mpr
    linarith only [mul_le_mul_of_nonneg_left hb'.le hp, hp]
  exact ⟨hb', by linarith only [hℓ, hb, hξ, he]⟩

/-- With ξ fixed from the mixed-star theorem, first choose the two cutoffs,
then require the field to be sufficiently large. This proves the numerical
part of the order of choices on p. 15, including independence from q. -/
theorem choose_parameters (m : ℕ) {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ v e : ℝ, 0 < e ∧ e < ξ / 10^5 ∧ 0 < v ∧ v < e / 100 ∧ v + e < 1/4 ∧
      ∀ᶠ p : ℕ in atTop, Feasible m ξ v e p := by
  obtain ⟨e, he, he'⟩ := exists_between (lt_min
    (show 0 < ξ / 10^5 by positivity) (show (0:ℝ) < 1/1000 by norm_num))
  obtain ⟨heξ, he'⟩ := lt_min_iff.mp he'
  obtain ⟨v, hv, hv'⟩ := exists_between (show 0 < e / 100 by positivity)
  refine ⟨v, e, he, heξ, hv, hv', by linarith, ?_⟩
  let γ (p : ℕ) := 1 / Real.sqrt p
  have hnat : Tendsto (fun p : ℕ => (p : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hγ : Tendsto γ atTop (𝓝 0) := by
    simpa only [γ, one_div, Real.sqrt_inv, Real.sqrt_zero] using
      (hnat.const_div_atTop 1).sqrt
  have hl : Tendsto (fun p => γ p / (1-γ p)) atTop (𝓝 0) := by
    simpa only [Pi.div_apply, zero_div] using
      hγ.div (hγ.const_sub 1) (by norm_num : (1:ℝ) - 0 ≠ 0)
  have hα := ((hnat.const_div_atTop 4).const_add (4*v)).add (hγ.const_mul 2)
  have hβ := (hl.const_mul 4).add hγ
  have ha : 4 * v + 0 + 2 * 0 < e / 4 := by linarith
  have hb : 4 * (0:ℝ) + 0 < e * Real.sqrt v / 20 := by
    norm_num
    positivity
  have hdist (c d : ℝ) (hd : 0 < d) :
      ∀ᶠ p : ℕ in atTop, 1/2 < 1 - c / (p * d) := by
    have h := ((hnat.const_div_atTop c).div_const d).const_sub 1
    simp only [div_div_eq_mul_div, zero_mul, zero_div, sub_zero] at h
    simpa only [div_div_eq_mul_div, div_div, mul_one] using
      h.eventually_const_lt (by norm_num : (1:ℝ)/2 < 1)
  filter_upwards [hγ.eventually_lt_const he, hα.eventually_lt_const ha,
    hβ.eventually_lt_const hb, hl.eventually_lt_const (show 0 < v/4 by positivity),
    hdist 1 (1-e) (by linarith), hdist (5 * (m:ℝ) + 1) (1-v-e) (by linarith)]
    with p hg hA hB hC hD hE
  have h := beta_small he he' heξ (show 0 ≤ γ p by unfold γ; positivity) hg
  exact ⟨hg.trans (by linarith), ⟨hv,he,hA,hB,hC⟩, h.1, h.2, hD, hE⟩

end Parameters

/-- A second first-crossing argument, p. 14. Each increment of C is the
mass of one small connected component. If limits of partial unions have a
mass floor 1/q, the total mass of these components tends to zero. -/
theorem discarded_components (hq : 0 < q)
    (C : ℕ → ℕ → ℝ) (K : ℕ → ℕ)
    (h₀ : ∀ n, C n 0 = 0) (hpos : ∀ n, 0 ≤ C n (K n))
    (hs : ∀ n i, i < K n → C n (i+1) ≤ C n i + 1 / (2*q))
    (hlim : ∀ (φ j : ℕ → ℕ), StrictMono φ → (∀ n, j n ≤ K (φ n)) →
      ∀ a : ℝ, 0 < a → Tendsto (fun n => C (φ n) (j n)) atTop (𝓝 a) → 1 / q ≤ a) :
    Tendsto (fun n => C n (K n)) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · exact fun a ha => Eventually.of_forall fun n => ha.trans_le (hpos n)
  intro ε hε
  by_contra hbad
  obtain ⟨φ, hφ, hφ'⟩ := extraction_of_frequently_atTop (not_eventually.mp hbad)
  obtain ⟨a, ha, ha'⟩ := exists_between (lt_min hε (show 0 < 1 / (4*q) by positivity))
  obtain ⟨haε, haq⟩ := lt_min_iff.mp ha'
  choose j hj hj₀ hj₁ using fun n =>
    first_crossing (C (φ n)) ha (h₀ _) (hs _) (haε.le.trans (le_of_not_gt (hφ' n)))
  obtain ⟨s, hst, ψ, hψ, hs'⟩ := isCompact_Icc.tendsto_subseq
    (s := Set.Icc a (a + 1 / (2*q))) (x := fun n => C (φ n) (j n))
    (fun n => ⟨hj₀ n, hj₁ n⟩)
  have h := hlim (φ ∘ ψ) (j ∘ ψ) (hφ.comp hψ) (fun n => hj (ψ n)) s (ha.trans_le hst.1) hs'
  have ht : 1 / (4*q) + 1 / (2*q) < 1 / q := by
    rw [← div_div, ← div_div, ← add_div]
    exact div_lt_div_of_pos_right (by norm_num) hq
  linarith only [haq, ht, h, hst.2]

/-- Global distance from the surviving component mass bound and the
walk estimate for the support Z of nonzero local views. Here z is ν(Z),
c is component mass, w is within-component word weight and W is global
weight. -/
theorem distance (hq : 0 < q) (hl : l < 1 / 2) {z c w W : ℝ}
    (hz : 0 < z) (hc : 1 / (2*q) ≤ c)
    (hwalk : 1 / 2 * z ≤ z ^ 2 + l * z)
    (hw : 1 / 2 * z ≤ w) (hW : c * w ≤ W) :
    0 < 1 / 2 * (1 / 2 - l) / (2*q) ∧ 1 / 2 * (1 / 2 - l) / (2*q) ≤ W := by
  have h₁ : 1 / 2 - l ≤ z := by
    apply le_of_mul_le_mul_right _ hz
    linarith only [hwalk]
  have h₂ : 1 / 2 * (1 / 2 - l) ≤ w := by linarith only [h₁, hw]
  have hp : 0 < 1 / 2 - l := sub_pos.mpr hl
  have hu : 0 < 1 / 2 * (1 / 2 - l) := by positivity
  refine ⟨div_pos hu (by positivity), ?_⟩
  rw [div_eq_mul_one_div, mul_comm]
  exact (mul_le_mul hc h₂ hu.le ((by positivity : 0 < 1/(2*q)).le.trans hc)).trans hW

section Disagreement
open Finset
open scoped Classical

variable {V : Type*} [Fintype V]
/-- The moment and tail conclusions of (H6), for arbitrary nonnegative
vertex weights. The common edge probability d is the first moment of f. -/
theorem h6 (μ f : V → ℝ) (hμ : ∀ i, 0 ≤ μ i) (hf : ∀ i, f i ∈ Set.Icc 0 1)
    {β d u : ℝ} (hmean : ∑ i, μ i * f i = d)
    (hu : d/4 ≤ u) (hlink : u ≤ (∑ i, μ i * (f i)^2) + β*d) :
    (1/4 - β) * d ≤ ∑ i, μ i * (f i)^2 ∧
    (1/4 - β - 1/16) * d ≤ ∑ i, if 1/16 ≤ f i then μ i else 0 := by
  constructor
  · linarith only [hu, hlink]
  have h : ∑ i, μ i * (f i)^2 ≤ ∑ i,
      (1/16 * (μ i * f i) + if 1/16 ≤ f i then μ i else 0) := by
    apply sum_le_sum
    intro i _
    by_cases ht : 1/16 ≤ f i
    · rw [if_pos ht]
      have hsq : (f i)^2 ≤ 1 := by nlinarith only [(hf i).1, (hf i).2]
      linarith only [mul_le_mul_of_nonneg_left hsq (hμ i), mul_nonneg (hμ i) (hf i).1]
    · rw [if_neg ht]
      have hsq := mul_le_mul_of_nonneg_right (le_of_not_ge ht) (hf i).1
      linarith only [mul_le_mul_of_nonneg_left hsq (hμ i)]
  rw [sum_add_distrib, ← mul_sum, hmean] at h
  linarith only [hu, hlink, h]

/-- The terminal potential argument from (H6) and (H7). The implication
hopt is the consequence of mixed-star repair at a locally optimal vertex.
The two link estimates hlink and hopposite are conditional probability
bounds, and hwalk is the upper component walk bound. -/
theorem terminal (μ f a : V → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (hf : ∀ i, f i ∈ Set.Icc 0 1) (ha : ∀ i, 0 ≤ a i)
    {β d u ξ t : ℝ} (hξ : 0 < ξ) (hβ : β < 1/16) (hl : 2*l + β < ξ / 256)
    (hmean : ∑ i, μ i * f i = d) (hu : d/4 ≤ u)
    (hlink : u ≤ (∑ i, μ i * (f i)^2) + β*d)
    (hopt : ∀ i, 1/16 ≤ f i → ξ ≤ a i)
    (hopposite : ∑ i, μ i * (f i * a i) ≤ 2*t + β*d)
    (hwalk : t ≤ d^2 + l*d)
    (hsmall : d < ξ / 512) : d = 0 := by
  have hd : 0 ≤ d := hmean ▸ sum_nonneg (fun i _ => mul_nonneg (hμ i) (hf i).1)
  have ht := (h6 μ f hμ hf hmean hu hlink).2
  have ht' : d / 8 ≤ ∑ i, if 1/16 ≤ f i then μ i else 0 := by
    linarith only [ht, mul_le_mul_of_nonneg_right hβ.le hd]
  have hu' : 1/16 * ξ * (d / 8) ≤ ∑ i, μ i * (f i * a i) := by
    apply (mul_le_mul_of_nonneg_left ht' (show 0 ≤ 1/16 * ξ by positivity)).trans
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    by_cases hi : 1/16 ≤ f i
    · rw [if_pos hi, mul_comm]
      exact mul_le_mul_of_nonneg_left (mul_le_mul hi (hopt i hi) hξ.le (hf i).1) (hμ i)
    · rw [if_neg hi, mul_zero]
      exact mul_nonneg (hμ i) (mul_nonneg (hf i).1 (ha i))
  by_contra hn
  have hp := hd.lt_of_ne (Ne.symm hn)
  linarith only [hu', hopposite, hwalk, mul_lt_mul_of_pos_right hl hp,
    mul_lt_mul_of_pos_right hsmall hp]

end Disagreement
end LinearTest.Pruning
