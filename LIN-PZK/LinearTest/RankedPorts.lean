import LinearTest.RankSelection
import LinearTest.ExternalPorts
import LinearTest.BitProfiles

/-! # Selecting a nonempty chart with external addresses (P §5)

One rank is selected for all queries and any additional chart cost.
Only the unconditioned point law is dominated. The last term also bounds
profile discrepancies by errors of links along internal paths.
-/
noncomputable section
namespace LinearTest.BitGame.ExternalPorts
open Character Equiv Parity Finset
open scoped BigOperators Classical

variable {I M K J H E A R T : Type} [Fintype I] [Fintype A] [DecidableEq A]
    [Fintype R] [Nonempty R] [Fintype T]
    {r : A → ℕ} {p : ℕ} [Fact p.Prime]
    {X B : I → Type} [∀ i, Fintype (X i)] [∀ i, CommGroup (B i)]
    (n : ℕ) (w : I → ℝ) (D : ∀ i, X i → Patch (Atom.Pt r) (B i) p)
    (Y : ∀ i, K → Perm (X i)) (label : ∀ i, J × H → X i → B i)
    (S : Name M J E → Perm (Atom.Pt r)) (f : A → ZMod p)
    (u : Test.W (Name M J E) → Bool)
    (Q : R → Access M K J H) (v : T → Test (Name M J E))
    {δ C c : ℝ}

variable [∀ i, Fintype (B i)]

def rankCost (δ : ℝ) (F : ∀ i, Links (D i)) (extra : I → ℝ) (i : I) :=
  repairMean (D i) f + (𝔼 a, displacement (D i) (Y i) (label i) S (Q a)) +
    (𝔼 a, 𝔼 x, pathError (D i) (Y i) (F i) (chart (Q a)) x) / δ + extra i

variable [∀ i, Nonempty (X i)]

theorem ranked (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1)
    (hB : ∀ i, ∀ a : B i, a*a=1) (h2 : (2 : ZMod p) ≠ 0)
    (hd : 0 < δ) (hd' : δ ≤ 1) (hc : 0 ≤ C) (hCov : MixtureCoverage w D C)
    (hsize : ∀ i x, 0 < (D i x).size) (hrel : ∀ i x, δ * (D i x).size ≤ (D i x).d)
    (hC : ∀ i x, Invariant (pull _ (D i x).τ) (D i x).code)
    (hmin : ∀ i x, Minimum (D i x).code (D i x).d)
    (hg : ∀ i x, (D i x).g ∈ (D i x).code) (hne : ∀ i x, (D i x).g ≠ 0)
    (hk : ∀ a, (Q a).native.k ≤ n)
    (hdom : Dominates p (fun a => (Q a).native) v c)
    (F : ∀ i, Links (D i)) (extra : I → ℝ) :
    ∃ i, 0 < w i ∧ Nonempty (X i) ∧
      δ * (𝔼 a, 𝔼 x, reject (Y i) (table n (D i) (label i)) (chart (Q a)) x) +
        2^n * extra i ≤
      2^n * (C * (c * (𝔼 t, Test.pointLoss u S f (v t))) +
        ∑ j, w j * rankCost D Y label S f Q δ F extra j) := by
  obtain ⟨i,hi,he⟩ := select_rank w D S f u (fun a => (Q a).native) v hCov hw ht hc hdom
    (rankCost D Y label S f Q δ F extra)
  refine ⟨i,hi,inferInstance,?_⟩
  have hj := joint_local n (D i) (Y i) (label i) S f (hB i) h2 hd' (hsize i) (hrel i)
    (hC i) (hmin i) (hg i) (hne i) Q hk
  have hp : (𝔼 a, discrepancy n (D i) (Y i) (chart (Q a))) ≤
      2^n * ((𝔼 a, 𝔼 x, pathError (D i) (Y i) (F i) (chart (Q a)) x) / δ) := by
    rw [← mul_div_assoc,le_div_iff₀ hd,mul_comm,mul_expect,mul_expect]
    exact expect_le_expect fun a _ => discrepancy_bound n (D i) (Y i) (F i) (chart (Q a))
      (hsize i) (hrel i) (hC i) (hmin i) (hg i)
  apply le_trans _ (mul_le_mul_of_nonneg_left he (by positivity : (0:ℝ) ≤ 2^n))
  unfold rankWeight rankCost
  try dsimp only
  linarith only [hj,hp]

end LinearTest.BitGame.ExternalPorts
