import LinearTest.ChartTape
import LinearTest.DecompComponent

/-! # Test and invariance costs on a selected component -/
noncomputable section
namespace LinearTest.ChartsRecovery
open Filter Equiv Hamming Finset ExpanderMass Decomp
open scoped Topology Classical BigOperators Matrix

variable {r : ℕ} {I L S X Y Γ : Type} [Fintype Y] [Fintype S]
    (Q : Tape r I L) (b : I → S → Γ) (Z : (Fin r → ℤ) → Γ)
    (σ : Γ → Perm X) (π : Q.J → X → L)

def reads (ω : Q.Ω) (x : X) := Q.accept ω fun k => π (Q.name ω k) (σ (Z (Q.off ω k)) x)

def consistent (j : Q.J) (s : S) (x : X) := π j (σ (b (Q.ty j) s) x) = π j x

def localLoss (x : X) : ℝ :=
  (𝔼 ω, if reads Q Z σ π ω x then (0:ℝ) else 1) +
  (𝔼 ω, ∑ k, ∑ s, if consistent Q b σ π (Q.name ω k) s x then (0:ℝ) else 1)

theorem localLoss_nn (x : X) : 0 ≤ localLoss Q b Z σ π x := by
  apply add_nonneg
  · exact expect_nonneg fun _ _ => by split <;> norm_num
  · exact expect_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      by split <;> norm_num

variable (e : Y → X)

theorem local_mean :
    (𝔼 y, localLoss Q b Z σ π (e y)) =
      (𝔼 ω, rate (reads Q Z σ π ω ∘ e)) +
      (𝔼 ω, ∑ k, ∑ s, rate (consistent Q b σ π (Q.name ω k) s ∘ e)) := by
  simp only [localLoss,expect_add_distrib,rate_expect,Function.comp_apply]
  congr 1
  · rw [expect_comm]
  · rw [expect_comm]
    simp_rw [expect_sum_comm]

theorem full_mean [Fintype X] : (𝔼 x, localLoss Q b Z σ π x) = nativeLoss Q b Z σ π := by
  refine (local_mean Q b Z σ π id).trans ?_
  simp only [nativeLoss,rawLoss,cutMean,Component.cuts,← rate_eq,Function.comp_id]
  rfl

variable (τ : Γ → Perm Y)

def miss (g : Γ) : ℝ := density {y | σ g (e y) ≠ e (τ g y)}

theorem changed_slots {q : ℕ} {F : Finset (Fin r → ℤ)} (hq : Limited Q q F)
    {δ : ℝ} (h0 : 0 ≤ δ) (hz : ∀ z ∈ F, miss σ e τ (Z z) ≤ δ) :
    rawLoss Q Z τ (fun j => π j ∘ e) ≤ (𝔼 ω, rate (reads Q Z σ π ω ∘ e)) + q * δ := by
  have ho := occurrences Q hq (fun ω k => miss σ e τ (Z (Q.off ω k)))
    h0 (fun ω k => hz _ ((hq ω).2 k))
  refine le_trans ?_ (add_le_add le_rfl ho)
  rw [← expect_add_distrib]
  apply expect_le_expect
  intro ω _
  simp only [miss,← rate_eq]
  refine le_trans (rate_mono ?_) ((rate_both _ _).trans (add_le_add le_rfl (rate_all _)))
  rintro y ⟨hy,hk⟩
  exact (congrArg (Q.accept ω) (funext fun k => congrArg (π (Q.name ω k)) (hk k))).mp hy

theorem changed_arrows {q : ℕ} {F : Finset (Fin r → ℤ)} (hq : Limited Q q F)
    {δ : ℝ} (h0 : 0 ≤ δ) (hb : ∀ j s, miss σ e τ (b j s) ≤ δ) :
    cutMean Q b τ (fun j => π j ∘ e) ≤
      (𝔼 ω, ∑ k, ∑ s, rate (consistent Q b σ π (Q.name ω k) s ∘ e)) +
        q * (Fintype.card S * δ) := by
  have ho := occurrences Q hq
    (fun ω k => ∑ s, miss σ e τ (b (Q.ty (Q.name ω k)) s))
    (by positivity : 0 ≤ (Fintype.card S:ℝ) * δ) (fun ω k => by
      simpa only [sum_const,card_univ,nsmul_eq_mul] using sum_le_sum (s := univ)
        fun s _ => hb (Q.ty (Q.name ω k)) s)
  refine le_trans ?_ (add_le_add le_rfl ho)
  rw [← expect_add_distrib]
  apply expect_le_expect
  intro ω _
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro k _
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro s _
  rw [miss,← rate_eq,← rate_eq]
  refine le_trans (rate_mono ?_) (rate_both _ _)
  rintro y ⟨hy,hs⟩
  exact (congrArg (π (Q.name ω k)) hs).symm.trans hy

theorem change_loss {q : ℕ} {F : Finset (Fin r → ℤ)} (hq : Limited Q q F)
    {δ : ℝ} (h0 : 0 ≤ δ) (hz : ∀ z ∈ F, miss σ e τ (Z z) ≤ δ)
    (hb : ∀ j s, miss σ e τ (b j s) ≤ δ) :
    nativeLoss Q b Z τ (fun j => π j ∘ e) ≤
      (𝔼 y, localLoss Q b Z σ π (e y)) + q * δ + q * (Fintype.card S * δ) := by
  rw [nativeLoss,local_mean]
  linarith only [changed_slots Q Z σ π e τ hq h0 hz,changed_arrows Q b σ π e τ hq h0 hb]

end LinearTest.ChartsRecovery
