import LinearTest.UniformT

/-!
# Uniform displacement from generator errors along arbitrary filters
-/
noncomputable section
namespace LinearTest.UniformT
open Filter
open scoped Topology

variable {Γ : Type} [Group Γ]
variable {E : ℕ → Type} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℂ (E n)]

/-- Invariance on a generating set suffices for pointwise invariance, even
along a non-countably-generated filter. -/
theorem pointwise {l : Filter ℕ} {S : Set Γ} (hS : Subgroup.closure S = ⊤)
    (π : ∀ n, Γ →* (E n ≃ₗᵢ[ℂ] E n)) (x : ∀ n, E n)
    (hx : ∀ g ∈ S, Tendsto (fun n => ‖π n g (x n) - x n‖) l (𝓝 0)) :
    ∀ g, Tendsto (fun n => ‖π n g (x n) - x n‖) l (𝓝 0) := by
  intro g
  have hg : g ∈ Subgroup.closure S := by rw [hS]; exact Subgroup.mem_top _
  induction hg using Subgroup.closure_induction with
  | mem a ha => exact hx a ha
  | one =>
    have he (n : ℕ) : ‖π n 1 (x n) - x n‖ = 0 := by
      rw [map_one]
      exact norm_sub_eq_zero_iff.mpr rfl
    simp only [he]
    exact tendsto_const_nhds
  | mul a b _ _ ha hb =>
    have ht := hb.add ha
    rw [zero_add] at ht
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) ht
    rw [RelativeT.act_mul]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (π n a (x n)) _).trans (add_le_add ?_ le_rfl)
    rw [← map_sub, LinearIsometryEquiv.norm_map]
  | inv a _ ha =>
    refine ha.congr' (Eventually.of_forall fun n => ?_)
    change _ = ‖π n a⁻¹ (x n) - x n‖
    rw [← (π n a).norm_map (π n a⁻¹ (x n) - x n), map_sub, ← RelativeT.act_mul,
      mul_inv_cancel, map_one]
    exact norm_sub_rev _ _

/-- The finite displacement bound in a single Hilbert sum gives a fixed
exceptional set of coordinates for all subgroup elements simultaneously.
In particular the statement applies directly to ultrafilter limits. -/
theorem eventually_all [Countable Γ] {l : Filter ℕ}
    {N : Subgroup Γ} [N.Normal] (h : RelativeT.Property Γ N)
    [∀ n, CompleteSpace (E n)] (π : ∀ n, Γ →* (E n ≃ₗᵢ[ℂ] E n)) (x : ∀ n, E n)
    (hx : ∀ g, Tendsto (fun n => ‖π n g (x n) - x n‖) l (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in l, ∀ g ∈ N, ‖π n g (x n) - x n‖ < ε := by
  have hf := (RelativeT.property_iff_finiteTests Γ N).mp h
  obtain ⟨S,c,hc,hs⟩ := RelativeT.finite_displacement hf (directSum π)
  have hlt : ∀ᶠ n in l, ∀ a ∈ S, ‖π n a (x n) - x n‖ < c * (ε / 2) :=
    (eventually_all_finset S).mpr fun a _ =>
      (hx a).eventually_lt_const (mul_pos hc (half_pos hε))
  filter_upwards [hlt] with n hn
  let v := lp.single (E := E) 2 n (x n)
  obtain ⟨y,hy,a,ha,ha'⟩ := hs v
  have hd : ‖y - v‖ < ε / 2 := by
    apply (mul_lt_mul_iff_of_pos_left hc).mp
    exact ha'.trans_lt (by simpa only [v, displacement] using hn a ha)
  intro g hg
  rw [← displacement π g n (x n)]
  change ‖directSum π g v - v‖ < ε
  calc
    _ ≤ ‖directSum π g v - y‖ + ‖y - v‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ = ‖directSum π g v - directSum π g y‖ + ‖y - v‖ := by rw [hy g hg]
    _ = ‖y - v‖ + ‖y - v‖ := by rw [← map_sub, LinearIsometryEquiv.norm_map, norm_sub_rev v]
    _ < ε := by simpa only [add_halves] using add_lt_add hd hd

theorem uniform_filter_of_pointwise [Countable Γ] {l : Filter ℕ} (h : RelativeT.Property Γ ⊤)
    [∀ n, CompleteSpace (E n)] (π : ∀ n, Γ →* (E n ≃ₗᵢ[ℂ] E n)) (x : ∀ n, E n)
    (hx : ∀ g, Tendsto (fun n => ‖π n g (x n) - x n‖) l (𝓝 0))
    (g : ℕ → Γ) : Tendsto (fun n => ‖π n (g n) (x n) - x n‖) l (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [eventually_all h π x hx hε] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  exact hn (g n) (Subgroup.mem_top _)

theorem uniform_filter [Countable Γ] {l : Filter ℕ} (h : RelativeT.Property Γ ⊤)
    {S : Set Γ} (hS : Subgroup.closure S = ⊤) [∀ n, CompleteSpace (E n)]
    (π : ∀ n, Γ →* (E n ≃ₗᵢ[ℂ] E n)) (x : ∀ n, E n)
    (hx : ∀ g ∈ S, Tendsto (fun n => ‖π n g (x n) - x n‖) l (𝓝 0))
    (g : ℕ → Γ) : Tendsto (fun n => ‖π n (g n) (x n) - x n‖) l (𝓝 0) :=
  uniform_filter_of_pointwise h π x (pointwise hS π x hx) g

end LinearTest.UniformT
