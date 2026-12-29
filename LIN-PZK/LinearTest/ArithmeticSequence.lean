import LinearTest.ArithmeticComplete

/-!
# From conditional failure bounds to eventual natural witnesses (P §6)

A finite family of nonnegative upper bounds controls the conditional
error at each outer root. Only their individual averages need be small.
Their number, unlike the code and the cyclic period, stays bounded.
-/
noncomputable section
namespace LinearTest.Arithmetic
open InnerReadout Finset Filter GateFit
open scoped BigOperators Topology

variable {k M L E J : ℕ} [NeZero M] [NeZero L] {H : PolyGate.Poly k} {ξ : ℝ}

/-- Separate mean bounds for conditional errors. The local tests are the
measurements on the actual active branch, with their common upper bound
given by the sum at the same pair of roots. -/
def InnerRates (J : ℕ) (ξ : ℝ) (A D : GateFit.Wire M) : Prop :=
  ∃ (B : Valuation.Reports M) (U : Inner M) (e : Fin J → NestedGate.Pair M → ℝ),
    Carry.Rounding B A.b D.b A.a D.a ∧ Nonempty (Sharing U) ∧
    (∀ i p, 0 ≤ e i p) ∧ (∀ i, (𝔼 p, e i p) ≤ ξ) ∧
    ∀ p, (∑ i, e i p) < 1 → LocalChecks B U p (∑ i, e i p)

theorem InnerRates.measured {A D : GateFit.Wire M} (h : InnerRates J ξ A D)
    (hb : J * ξ ≤ 1 / 10^22) : NestedChecks A D := by
  obtain ⟨B,U,e,hr,hs,hpos,ha,hc⟩ := h
  refine ⟨B,U,fun p => ∑ i, e i p,hr,hs,fun p => sum_nonneg fun i _ => hpos i p,?_,hc⟩
  have hsum : (∑ i, 𝔼 p, e i p) ≤ 1 / 10^22 := by
    apply (sum_le_sum (s := univ) (fun i _ => ha i)).trans
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using hb
  rw [sum_comm]
  have he (i) : ∑ p, e i p = (M : ℝ)^2 * 𝔼 p, e i p := by
    rw [← Fintype.card_mul_expect]
    simp only [NestedGate.Pair,Fintype.card_prod,ZMod.card,Nat.cast_mul,sq]
  simp_rw [he]
  rw [← mul_sum, div_eq_mul_one_div ((M:ℝ)^2)]
  exact mul_le_mul_of_nonneg_left hsum (sq_nonneg _)

structure Measurements (H : PolyGate.Poly k) (J L E : ℕ) [NeZero L] (ξ : ℝ)
    (P : Reg H → GateFit.Wire M) : Prop where
  nonneg : 0 ≤ ξ
  wire : ∀ i, WireTest ξ (P i)
  unit : UnitTest ξ (P .unit)
  gate : ∀ g ∈ Circuit H, GateTest ξ .unit P g
  inner : ∀ i, InnerRates J ξ (P (.old i)) (P .scale)
  external : Nonempty (ExternalFit.Tests L E ξ (P .scale).W.f (P (.old (PolyGate.code H))).W.f)

theorem Measurements.decode {P : Reg H → GateFit.Wire M} (h : Measurements H J L E ξ P)
    (hL : 1 < L) (hE : E < L) (hξ : ξ ≤ 1 / 10^16) (hj : J * ξ ≤ 1 / 10^22) :
    ∃ y, PolyGate.eval H E 0 y = 0 :=
  recover (P := P) hL hE
    ⟨⟨h.nonneg,ExternalFit.q_small hξ,h.wire,h.unit,h.gate⟩,
      fun i => (h.inner i).measured hj,h.external⟩

omit [NeZero M] [NeZero L] in
theorem eventual_witness {M L E : ℕ → ℕ} [∀ i, NeZero (M i)] [∀ i, NeZero (L i)]
    (hL : ∀ i, 1 < L i) (hE : ∀ i, E i < L i) {ξ : ℕ → ℝ}
    (P : ∀ i, Reg H → GateFit.Wire (M i))
    (h : ∀ i, Measurements H J (L i) (E i) (ξ i) (P i))
    (hξ : Tendsto ξ atTop (𝓝 0)) :
    ∀ᶠ i in atTop, ∃ y : Fin k → ℕ, PolyGate.eval H (E i) 0 y = 0 := by
  have hj : Tendsto (fun i => (J : ℝ) * ξ i) atTop (𝓝 0) := by
    simpa only [mul_zero] using hξ.const_mul (J : ℝ)
  filter_upwards [hξ.eventually (gt_mem_nhds (show (0:ℝ) < 1 / 10^16 by norm_num)),
    hj.eventually (gt_mem_nhds (show (0:ℝ) < 1 / 10^22 by norm_num))] with i hi hi'
  exact (h i).decode (hL i) (hE i) (le_of_lt hi) (le_of_lt hi')

end LinearTest.Arithmetic
