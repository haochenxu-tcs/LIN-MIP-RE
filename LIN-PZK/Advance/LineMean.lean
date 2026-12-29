import Advance.LineTrim

/-! # Removing the enlargement under exactly the tested laws -/
noncomputable section
namespace LinearTest.Path
open Matrix Finset Equiv Filter Atom Correction
open scoped Matrix Classical Topology
attribute [local instance] Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace
set_option maxHeartbeats 450000
set_option synthInstance.maxSize 4096


variable {n A F : ℕ → Type} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
    [∀ i, Nonempty (n i)] [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    {r : ∀ i, A i → ℕ} {k : ℕ → ℕ}
    [∀ i, Fintype (F i)] {V : ∀ i, F i → unitaryGroup (n i) ℂ}
    {C : ∀ i, Subalgebra ℂ (Matrix (n i) (n i) ℂ)}

theorem weighted_trim {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0))
    {ν D E : ∀ i, F i → ℝ} (hn : ∀ i g, 0 ≤ ν i g) (hm : ∀ i, ∑ g, ν i g = 1)
    (he : Tendsto (fun i => ∑ g, ν i g * E i g ^2) atTop (𝓝 0))
    (h : ∀ᶠ i in atTop, ∀ g, D i g ^2 ≤ 4 * b i ^2 + 16 * E i g ^2) :
    Tendsto (fun i => ∑ g, ν i g * D i g ^2) atTop (𝓝 0) := by
  have ht := ((hb.pow 2).const_mul 4).add (he.const_mul 16)
  rw [zero_pow (by decide : 2 ≠ 0),mul_zero,mul_zero,add_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun i =>
    sum_nonneg fun g _ => mul_nonneg (hn i g) (sq_nonneg _)) ?_ ht
  filter_upwards [h] with i hi
  refine (sum_le_sum (s:=univ) fun g _ => mul_le_mul_of_nonneg_left (hi g) (hn i g)).trans_eq ?_
  simp only [mul_add,sum_add_distrib,← Finset.sum_mul,hm,one_mul]
  apply congrArg (fun x : ℝ => 4 * b i ^2 + x)
  rw [Finset.mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem trim_eventually (hk : Tendsto (fun i => (k i : ℝ) / Fintype.card (n i))
    atTop (𝓝 0)) : ∀ᶠ i in atTop, k i ≤ Fintype.card (n i) := by
  filter_upwards [hk.eventually_le_const zero_lt_one] with i hi
  rw [div_le_iff₀ (by positivity),one_mul] at hi
  exact_mod_cast hi

variable (e : ∀ i, n i ≃ Pt (r i)) (W : ∀ i, U (r i))
    {R : ∀ i, F i → U (extend (r i) (k i))}
    (hk : Tendsto (fun i => (k i : ℝ) / Fintype.card (n i)) atTop (𝓝 0))
    {ν : ∀ i, F i → ℝ} (hn : ∀ i g, 0 ≤ ν i g) (hm : ∀ i, ∑ g, ν i g = 1)
    (he : Tendsto (fun i => lawError (R i)
      (fun g => lifted (e i) (W i) (k i) (V i g)) (ν i)) atTop (𝓝 0))

include hk hn hm he

theorem mean_sign (hr : ∀ i a, 0 < r i a)
    (hz : ∀ i B, B ∈ (C i).map (Frame.change (e i) (W i)) ↔ ∃ f, B = diagA (r i) f)
    (s : ∀ i, unitaryGroup (n i) ℂ) (hs : ∀ i, (s i).val ∈ C i)
    (hh : ∀ i, (s i).val.IsHermitian)
    {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0))
    (h : ∀ i g σ, ∃ τ, HS.dist₂ (R i g * signU (extend (r i) (k i)) σ * (R i g)⁻¹)
      (signU (extend (r i) (k i)) τ) ≤ b i) :
    ∃ M : ∀ i, F i → Matrix (n i) (n i) ℂ, (∀ i g, M i g ∈ C i) ∧
      Tendsto (fun i => ∑ g, ν i g * Internal.delta
        (V i g * s i * (V i g)⁻¹).val (M i g)^2) atTop (𝓝 0) := by
  have hx (i) (g : F i) : ∃ M ∈ C i, k i ≤ Fintype.card (n i) →
      Internal.delta (V i g * s i * (V i g)⁻¹).val M ^2 ≤
      4*b i^2 + 16*HS.dist₂ (R i g) (lifted (e i) (W i) (k i) (V i g))^2 := by
    by_cases hki : k i ≤ Fintype.card (n i)
    · obtain ⟨M,hM,hb'⟩ := trim_sign (e i) (W i) (hr i) (hz i)
        (s i) (hs i) (hh i) hki (V i g) (R i g) (h i g)
      exact ⟨M,hM,fun _ => hb'⟩
    · exact ⟨0,(C i).zero_mem,fun h => (hki h).elim⟩
  choose M hM hM' using hx
  refine ⟨M,hM,weighted_trim hb hn hm
    (E:=fun i g => HS.dist₂ (R i g) (lifted (e i) (W i) (k i) (V i g))) he ?_⟩
  filter_upwards [trim_eventually hk] with i hi
  exact fun g => hM' i g hi

theorem mean_comm (K : ∀ i, unitaryGroup (n i) ℂ)
    {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0))
    (h : ∀ i g, HS.dist₂ (R i g * lifted (e i) (W i) (k i) (K i))
      (lifted (e i) (W i) (k i) (K i) * R i g) ≤ b i) :
    Tendsto (fun i => ∑ g, ν i g * HS.dist₂
      (V i g * K i) (K i * V i g)^2) atTop (𝓝 0) := by
  refine weighted_trim hb hn hm
    (E:=fun i g => HS.dist₂ (R i g) (lifted (e i) (W i) (k i) (V i g))) he ?_
  filter_upwards [trim_eventually hk] with i hi
  exact fun g => trim_comm (e i) (W i) hi (V i g) (K i) (R i g) (h i g)

end LinearTest.Path
