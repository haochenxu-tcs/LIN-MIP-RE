import LinearTest.DrawPoints
import LinearTest.DrawTrials
import LinearTest.RankedPorts

/-! # Reading a sampled arithmetic branch at a common rank
The bound uses the original fair-tape point loss. The constants 2 and
4 charge the independent selectors. Rank coverage, codes, links and the
repair and transport costs are still explicit geometric obligations. -/
noncomputable section
namespace LinearTest.Draw
open Finset Filter Parity Test BitGame ExternalPorts Atom Character
open scoped BigOperators Classical Topology

section
variable {m t k : ℕ} {K J H : Type} (E : Residue m)
  (ports : Parameters m t → Fin k → W K × J × Option (Fin 5))
  (accept : Parameters m t → Bits k → Bool)
  (v : Bits t → Test (Label (Name K J H) m))
  {A : Type} [Fintype A] [DecidableEq A] {r : A → ℕ} {p : ℕ} [Fact p.Prime]
  (S : Label (Name K J H) m → Equiv.Perm (Pt r)) (f : A → ZMod p)
  (u : W (Label (Name K J H) m) → Bool) (name : Gamma → Name K J H)

theorem trial_bound :
    (𝔼 a, pointLoss (fun _ => false) (S ∘ regroup) f (tableTrial E ports accept H p a)) ≤
    4 * (𝔼 z, pointLoss u S f (anchored name (sampler E ports accept v) z)) := by
  have hh := mix_right_le (externalTests name m) (sampler E ports accept v)
    (pointLoss u S f) (pointLoss_nn _ _ _)
  have ht := sampler_le E ports accept v S f u
  change _ ≤ 4 * (𝔼 z, pointLoss u S f
    (mix (externalTests name m) (sampler E ports accept v) z))
  linarith only [hh,ht]

variable {I : Type} [Fintype I]
    {X B : I → Type} [∀ i, Fintype (X i)] [∀ i, CommGroup (B i)]
    [∀ i, Fintype (B i)] [∀ i, Nonempty (X i)]
    (w : I → ℝ) (D : ∀ i, X i → Patch (Pt r) (B i) p)
    (Y : ∀ i, K → Equiv.Perm (X i)) (label : ∀ i, J × Residue m → X i → B i)
    {δ C : ℝ}

theorem sampled_rank (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1)
    (hB : ∀ i, ∀ a : B i, a*a=1) (h2 : (2 : ZMod p) ≠ 0)
    (hd : 0 < δ) (hd' : δ ≤ 1) (hc : 0 ≤ C) (hCov : MixtureCoverage w D C)
    (hsize : ∀ i x, 0 < (D i x).size) (hrel : ∀ i x, δ * (D i x).size ≤ (D i x).d)
    (hC : ∀ i x, Invariant (pull _ (D i x).τ) (D i x).code)
    (hmin : ∀ i x, Minimum (D i x).code (D i x).d)
    (hg : ∀ i x, (D i x).g ∈ (D i x).code) (hne : ∀ i x, (D i x).g ≠ 0)
    (F : ∀ i, Links (D i)) (extra : I → ℝ) :
    ∃ i, 0 < w i ∧ Nonempty (X i) ∧
      δ * (𝔼 a, 𝔼 x, reject (Y i) (table k (D i) (label i))
        (chart (query E ports accept a)) x) + 2^k * extra i ≤
      2^k * (C * (4 * (𝔼 z, pointLoss u S f (anchored name (sampler E ports accept v) z))) +
        ∑ j, w j * rankCost D Y label (S ∘ regroup) f (query E ports accept) δ F extra j) := by
  obtain ⟨i,hi,hx,h⟩ := ranked k w D Y label (S ∘ regroup) f (fun _ => false)
    (query E ports accept) (tableTrial E ports accept H p) hw ht hB h2 hd hd' hc hCov
    hsize hrel hC hmin hg hne (fun _ => le_rfl) (table_dominates E ports accept H p)
    F extra
  rw [one_mul] at h
  exact ⟨i,hi,hx,h.trans (mul_le_mul_of_nonneg_left (add_le_add_right
    (mul_le_mul_of_nonneg_left (trial_bound E ports accept v S f u name) hc) _) (by positivity))⟩

end

section
variable {m t : ℕ → ℕ} {k p : ℕ} [Fact p.Prime]
    {K J H A : ℕ → Type} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] {r : ∀ i, A i → ℕ}
    (E : ∀ i, Residue (m i))
    (ports : ∀ i, Parameters (m i) (t i) → Fin k → W (K i) × J i × Option (Fin 5))
    (accept : ∀ i, Parameters (m i) (t i) → Bits k → Bool)
    (v : ∀ i, Bits (t i) → Test (Label (Name (K i) (J i) (H i)) (m i)))
    (S : ∀ i, Label (Name (K i) (J i) (H i)) (m i) → Equiv.Perm (Pt (r i)))
    (f : ∀ i, A i → ZMod p)
    (u : ∀ i, W (Label (Name (K i) (J i) (H i)) (m i)) → Bool)
    {l : Filter ℕ}

theorem trial_limit
    (h : Tendsto (fun i => 𝔼 z, pointLoss (u i) (S i) (f i)
      (sampler (E i) (ports i) (accept i) (v i) z)) l (𝓝 0)) :
    Tendsto (fun i => 𝔼 a, pointLoss (fun _ => false) (S i ∘ regroup) (f i)
      (tableTrial (E i) (ports i) (accept i) (H i) p a)) l (𝓝 0) := by
  refine squeeze_zero (fun _ => expect_nonneg fun _ _ => pointLoss_nn _ _ _ _)
    (fun i => sampler_le (E i) (ports i) (accept i) (v i) (S i) (f i) (u i)) ?_
  simpa only [mul_zero] using h.const_mul 2

end
end LinearTest.Draw
