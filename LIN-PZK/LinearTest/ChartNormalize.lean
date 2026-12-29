import LinearTest.ChartControl
import LinearTest.VaryingCharts

/-! # Passing from the integer counts of D.2 to a joint probability estimate -/
noncomputable section
namespace LinearTest.ChartsRecovery
open Finset Equiv Hamming ExpanderMass
open scoped Classical BigOperators

variable {X Y J Ω I L S : Type} [Fintype X] [Fintype Y] [Fintype Ω] [Fintype J] [Fintype S]

theorem rate_all (P : J → X → Prop) :
    rate (fun x => ∀ j, P j x) ≤ ∑ j, rate (P j) := by
  unfold rate
  rw [← sum_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast union_tape P) (by positivity)

theorem transfer (T : (J → L) → Prop) (π : J → X → L) (u Z : J → Perm X) :
    rate (fun x => T (fun j => π j (u j x))) ≤
      rate (fun x => T (fun j => π j (Z j x))) + ∑ j, d (u j) (Z j) := by
  simp_rw [← rate_d]
  refine le_trans (rate_mono ?_) ((rate_both _ _).trans
    (add_le_add le_rfl (rate_all (fun j x => u j x = Z j x))))
  exact fun x hx => (congrArg T (funext fun j => congrArg (π j) (hx.2 j))).mpr hx.1

theorem normalize [Nonempty Y] [Nonempty X] (P : Ω → Y → Prop) (N : Ω → ℕ)
    (hc : (∑ ω, failures (P ω)) * Fintype.card X ≤ Fintype.card Y * ∑ ω, N ω) :
    (𝔼 ω, rate (P ω)) ≤ 𝔼 ω, (N ω : ℝ) / Fintype.card X := by
  simp only [rate,Fintype.expect_eq_sum_div_card,← sum_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [div_le_div_iff₀ (by positivity) (by positivity),mul_comm _ (Fintype.card Y : ℝ)]
  exact_mod_cast hc

def base (h ε : ℝ) : ℝ := 2 * ε + 3 * ε / h

def rounding (r : ℕ) (h ε c : ℝ) : ℝ :=
  (131 + 33 * (r:ℝ)) * base h ε + 2 * ((c + ε) / h)

theorem cuts_nn (σ : S → Perm X) (π : X → L) : 0 ≤ Component.cuts σ π :=
  sum_nonneg fun _ _ => density_nonneg _

theorem rounding_nn (r : ℕ) {h ε c : ℝ} (hh : 0 < h) (he : 0 ≤ ε) (hc : 0 ≤ c) :
    0 ≤ rounding r h ε c := by unfold rounding base; positivity

theorem floors {b r n : ℕ} {h ε c : ℝ} (hb : b ≤ r) (hn : 0 < n)
    (hh : 0 < h) (he : 0 ≤ ε) (hc : 0 ≤ c) :
    let E := ⌊base h ε * n⌋₊
    let D := ⌊((c+ε)/h)*n⌋₊
    ((↑(2*E + ((129+33*b)*E+2*D)) : ℝ) / n) ≤ rounding r h ε c := by
  intro E D
  have hx : 0 ≤ base h ε := by unfold base; positivity
  have hE : (E:ℝ) ≤ base h ε * n := Nat.floor_le (by positivity)
  have hD : (D:ℝ) ≤ (c+ε)/h * n := Nat.floor_le (by positivity)
  rw [div_le_iff₀ (by positivity)]
  push_cast
  unfold rounding
  calc
    _ = (131 + 33 * (b:ℝ)) * E + 2 * D := by ring
    _ ≤ (131 + 33 * (r:ℝ)) * (base h ε * n) + 2 * ((c+ε)/h * n) := by
      gcongr
    _ = _ := by ring

end LinearTest.ChartsRecovery
