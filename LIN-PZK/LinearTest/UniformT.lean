import LinearTest.RelativeT
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Uniform displacement in varying Hilbert spaces (P G.2, E 9.2)

Embed the n-th vector into the n-th summand of a single Hilbert sum.
Near-invariance for each fixed group element then gives closeness to the
fixed space in this one representation. This suffices for arbitrary
sequences of group elements. No bound on the norms of the input vectors
or dimensions of their spaces is needed.
-/
noncomputable section
namespace LinearTest.UniformT
open Filter
open scoped Topology ENNReal

variable {Γ : Type} [Group Γ]
variable {E : ℕ → Type} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℂ (E n)]

section DirectSum
variable (π : ∀ n, Γ →* (E n ≃ₗᵢ[ℂ] E n))

private def applySum (g : Γ) (x : lp E 2) : lp E 2 :=
  ⟨fun n => π n g (x n), by
    change Memℓp (fun n => π n g (x n)) 2
    have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
    rw [memℓp_gen_iff hp]
    simp only [LinearIsometryEquiv.norm_map]
    exact (memℓp_gen_iff hp).mp (lp.memℓp x)⟩

private theorem apply_mul (g h : Γ) (x : lp E 2) :
    applySum π (g*h) x = applySum π g (applySum π h x) :=
  lp.ext (funext fun n => RelativeT.act_mul (π n) g h (x n))

private theorem apply_one (x : lp E 2) : applySum π 1 x = x := by
  apply lp.ext
  funext n
  change π n 1 (x n) = x n
  rw [map_one]
  rfl

def directSum : Γ →* (lp E 2 ≃ₗᵢ[ℂ] lp E 2) where
  toFun g := {
    toFun := applySum π g
    invFun := applySum π g⁻¹
    left_inv x := by rw [← apply_mul, inv_mul_cancel, apply_one]
    right_inv x := by rw [← apply_mul, mul_inv_cancel, apply_one]
    map_add' x y := lp.ext (funext fun n => map_add (π n g) (x n) (y n))
    map_smul' z x := lp.ext (funext fun n => map_smul (π n g) z (x n))
    norm_map' x := by
      have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
      rw [lp.norm_eq_tsum_rpow hp,lp.norm_eq_tsum_rpow hp x]
      have he (n : ℕ) : ‖applySum π g x n‖ = ‖x n‖ := (π n g).norm_map _
      exact congrArg (fun z : ℝ => z ^ (1 / (2:ℝ≥0∞).toReal))
        (tsum_congr (fun n => congrArg (fun z : ℝ => z ^ (2:ℝ≥0∞).toReal) (he n))) }
  map_one' := LinearIsometryEquiv.ext (apply_one π)
  map_mul' g h := LinearIsometryEquiv.ext (apply_mul π g h)

theorem directSum_single (g : Γ) (n : ℕ) (x : E n) :
    directSum π g (lp.single (E := E) 2 n x) = lp.single (E := E) 2 n (π n g x) := by
  apply lp.ext
  funext k
  change π k g (lp.single (E := E) 2 n x k) = lp.single (E := E) 2 n (π n g x) k
  by_cases h : k = n
  · subst k
    rw [lp.single_apply_self,lp.single_apply_self]
  · rw [lp.single_apply_ne _ _ _ h,lp.single_apply_ne _ _ _ h,map_zero]

theorem displacement (g : Γ) (n : ℕ) (x : E n) :
    ‖directSum π g (lp.single (E := E) 2 n x) - lp.single (E := E) 2 n x‖ =
      ‖π n g x - x‖ := by
  rw [directSum_single,← lp.single_sub,lp.norm_single (by norm_num : 0 < (2:ℝ≥0∞))]

end DirectSum

theorem relative {N : Subgroup Γ} [N.Normal] (h : RelativeT.Property Γ N)
    [∀ n, CompleteSpace (E n)] (π : ∀ n, Γ →* (E n ≃ₗᵢ[ℂ] E n)) (x : ∀ n, E n)
    (hx : ∀ g, Tendsto (fun n => ‖π n g (x n) - x n‖) atTop (𝓝 0))
    (g : ℕ → Γ) (hg : ∀ n, g n ∈ N) :
    Tendsto (fun n => ‖π n (g n) (x n) - x n‖) atTop (𝓝 0) := by
  let v (n : ℕ) := lp.single (E := E) 2 n (x n)
  have hv (a : Γ) : Tendsto (fun n => ‖directSum π a (v n) - v n‖) atTop (𝓝 0) := by
    simpa only [v, displacement] using hx a
  obtain ⟨y,hy,he⟩ := RelativeT.close h (directSum π) v hv
  have hb (n : ℕ) : ‖π n (g n) (x n) - x n‖ ≤ ‖y n - v n‖ + ‖y n - v n‖ := by
    rw [← displacement π (g n) n (x n)]
    change ‖directSum π (g n) (v n) - v n‖ ≤ _
    refine (norm_sub_le_norm_sub_add_norm_sub _ (y n) _).trans (add_le_add ?_ le_rfl)
    calc
      _ = ‖directSum π (g n) (v n) - directSum π (g n) (y n)‖ := by rw [hy n _ (hg n)]
      _ ≤ _ := by rw [← map_sub, LinearIsometryEquiv.norm_map, norm_sub_rev]
  exact squeeze_zero (fun _ => norm_nonneg _) hb (by simpa only [zero_add] using he.add he)

theorem uniform (h : RelativeT.Property Γ ⊤) [∀ n, CompleteSpace (E n)]
    (π : ∀ n, Γ →* (E n ≃ₗᵢ[ℂ] E n)) (x : ∀ n, E n)
    (hx : ∀ g, Tendsto (fun n => ‖π n g (x n) - x n‖) atTop (𝓝 0))
    (g : ℕ → Γ) : Tendsto (fun n => ‖π n (g n) (x n) - x n‖) atTop (𝓝 0) :=
  relative h π x hx g (fun _ => Subgroup.mem_top _)

end LinearTest.UniformT
