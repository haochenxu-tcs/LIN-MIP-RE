import LinearTest.ChartNative
import LinearTest.ChartCentralizer

/-! # Indexed query laws and the two losses in chart recovery -/
noncomputable section
namespace LinearTest.ChartsRecovery
open Filter Equiv Hamming Finset ExpanderMass Decomp
open scoped Topology Classical BigOperators

structure Shape (r : ℕ) where
  width : ℕ
  v : Matrix (Fin r) (Fin width) ℤ
  w : Matrix (Fin width) (Fin r) ℤ
  split : w * v = 1

/-- Both the set of names and the random tape may vary with the model.
The type of a name is fixed across all its occurrences. -/
structure Tape (r : ℕ) (I L : Type) where
  J : Type
  Ω : Type
  [finite : Fintype Ω]
  ty : J → I
  ar : Ω → ℕ
  name : ∀ ω, Fin (ar ω) → J
  off : ∀ ω, Fin (ar ω) → Fin r → ℤ
  accept : ∀ ω, (Fin (ar ω) → L) → Prop

attribute [instance] Tape.finite

variable {r : ℕ} {I L S X Γ : Type} [Fintype X] [Fintype S] (D : I → Shape r)
    (Q : Tape r I L) (b : I → S → Γ) (Z : (Fin r → ℤ) → Γ)
    (σ : Γ → Perm X) (π : Q.J → X → L)

def rawLoss : ℝ :=
  𝔼 ω, rate (fun x => Q.accept ω (fun k =>
    π (Q.name ω k) (σ (Z (Q.off ω k)) x)))

def cutMean : ℝ :=
  𝔼 ω, ∑ k, Component.cuts (σ ∘ b (Q.ty (Q.name ω k))) (π (Q.name ω k))

def nativeLoss : ℝ := rawLoss Q Z σ π + cutMean Q b σ π

theorem cutMean_nn : 0 ≤ cutMean Q b σ π :=
  expect_nonneg fun _ _ => sum_nonneg fun _ _ => cuts_nn _ _

theorem rawLoss_nn : 0 ≤ rawLoss Q Z σ π := expect_nonneg fun _ _ => rate_nonneg _

def Tape.Tables (M : ℕ) := ∀ j, (Fin (D (Q.ty j)).width → ZMod M) → L

def joint (M : ℕ) [NeZero M] (f : Tape.Tables D Q M) : ℝ :=
  torusLoss (fun j => (D (Q.ty j)).width) (fun j => (D (Q.ty j)).v)
    Q.ar Q.name Q.off Q.accept M f

theorem joint_nn (M : ℕ) [NeZero M] (f : Tape.Tables D Q M) : 0 ≤ joint D Q M f :=
  expect_nonneg fun _ _ => rate_nonneg _

def Limited (q : ℕ) (F : Finset (Fin r → ℤ)) :=
  ∀ ω, Q.ar ω ≤ q ∧ ∀ k, Q.off ω k ∈ F

/-- An upper bound independent of the number of names or their frequencies. -/
theorem occurrences {q : ℕ} {F : Finset (Fin r → ℤ)} (hq : Limited Q q F)
    (f : ∀ ω, Fin (Q.ar ω) → ℝ) {e : ℝ} (he : 0 ≤ e)
    (hf : ∀ ω k, f ω k ≤ e) :
    (𝔼 ω, ∑ k, f ω k) ≤ (q:ℝ) * e := by
  cases isEmpty_or_nonempty Q.Ω with
  | inl _ => simp [Fintype.expect_eq_sum_div_card]; positivity
  | inr h => exact expect_le univ_nonempty (by
    intro ω _
    exact (sum_le_sum (s := univ) (fun k _ => hf ω k)).trans
      (by simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
        (show (∑ _ : Fin (Q.ar ω), e) ≤ (q:ℝ) * e by
          rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast (hq ω).1) he)))

theorem charge_bound {q : ℕ} {F : Finset (Fin r → ℤ)} (hq : Limited Q q F)
    {A : Type} [AddCommGroup A] (ρ : (Fin r → ℤ) →+ A) (U : A → Perm X)
    {ε h : ℝ} (hh : 0 < h) (hε : 0 ≤ ε)
    (hz : ∀ z ∈ F, d (U (ρ z)) (σ (Z z)) ≤ ε) :
    charge ρ U π (fun j => σ ∘ b (Q.ty j)) Q.ar Q.name Q.off
        (fun ω k => σ (Z (Q.off ω k))) h ε ≤
      q * (ε + rounding r h ε 0) + 2 / h * cutMean Q b σ π := by
  have he := occurrences Q hq (fun ω k => d (U (ρ (Q.off ω k))) (σ (Z (Q.off ω k))) +
      rounding r h ε 0) (add_nonneg hε (rounding_nn r hh hε le_rfl))
      fun ω k => add_le_add (hz _ ((hq ω).2 k)) le_rfl
  refine le_trans ?_ (add_le_add he le_rfl)
  unfold charge cutMean
  rw [mul_expect, ← expect_add_distrib]
  apply expect_le_expect
  intro ω _
  rw [mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro k _
  unfold rounding
  exact le_of_eq (by ring)

end LinearTest.ChartsRecovery
