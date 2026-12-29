import LinearTest.RankedPorts
import LinearTest.ChartNative

/-! # From actual bit accesses to common-period tables on a selected rank

The geometric inputs below are explicitly separate from the native
predicate cost. In particular, this theorem does not assert a group
stability theorem for arbitrary reflection matrices. -/
noncomputable section
namespace LinearTest.BitGame.ExternalPorts
open ChartsRecovery Character Equiv Parity Finset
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


variable {b : ℕ} (width : J × H → ℕ)
    (V : ∀ j, Matrix (Fin b) (Fin (width j)) ℤ)
    (W : ∀ j, Matrix (Fin (width j)) (Fin b) ℤ)
    (off : ∀ a, Fin (Q a).native.k → Fin b → ℤ)

def torus (M₀ : ℕ) [NeZero M₀] (g : ∀ j, (Fin (width j) → ZMod M₀) → Bool) :=
  torusLoss width V (fun a => (Q a).native.k)
    (fun a j => ((chart (Q a)).u j).2) off
    (fun a z => (Q a).native.accept z = true) M₀ g

def inverseSlot {U : Type} (Y₀ : K → Perm U) (a : R) (j : Fin (Q a).native.k) : Perm U :=
  (Words.word (Atom.orient Y₀) ((Q a).internal j))⁻¹

omit [Nonempty R] in
theorem cost_eq {U : Type} [Fintype U] (Y₀ : K → Perm U) (π : J × H → U → Bool) :
    (𝔼 a, rate (fun x => (Q a).native.accept
      (fun j => π ((chart (Q a)).u j).2 (inverseSlot Q Y₀ a j x)) = true)) =
    𝔼 a, 𝔼 x, reject Y₀ π (chart (Q a)) x := by
  simp_rw [rate_expect]
  apply expect_congr rfl
  intro a _
  apply expect_congr rfl
  intro x _
  unfold reject target inverseSlot chart
  split <;> simp_all only [if_true, if_false, ↓reduceIte]

variable {G : I → Type} [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)]
    {P : Type} [Fintype P] (ρ : ∀ i, (Fin b → ℤ) →+ G i)
    (U : ∀ i, G i → Perm (X i))
    (σ τ : ∀ i, J × H → P → Perm (X i))
    (L : ∀ i, J × H → Finset (Set (X i)))
    (h : ℝ) (ε : I → ℝ)

def chartCost (i : I) : ℝ :=
  ChartsRecovery.charge (ρ i) (U i) (table n (D i) (label i)) (σ i)
    (fun a => (Q a).native.k) (fun a j => ((chart (Q a)).u j).2)
    off (inverseSlot Q (Y i)) h (ε i)

variable [∀ i, Nonempty (X i)]

theorem ranked_tables (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1)
    (hB : ∀ i, ∀ a : B i, a*a=1) (h2 : (2 : ZMod p) ≠ 0)
    (hd : 0 < δ) (hd' : δ ≤ 1) (hc : 0 ≤ C) (hCov : MixtureCoverage w D C)
    (hsize : ∀ i x, 0 < (D i x).size) (hrel : ∀ i x, δ * (D i x).size ≤ (D i x).d)
    (hC : ∀ i x, Invariant (pull _ (D i x).τ) (D i x).code)
    (hmin : ∀ i x, Minimum (D i x).code (D i x).d)
    (hg : ∀ i x, (D i x).g ∈ (D i x).code) (hne : ∀ i x, (D i x).g ≠ 0)
    (hk : ∀ a, (Q a).native.k ≤ n)
    (hdom : Dominates p (fun a => (Q a).native) v c)
    (F : ∀ i, Links (D i)) 
    (hh : 0 < h) (hε : ∀ i, 0 ≤ ε i) (hs : ∀ j, W j * V j = 1)
    (dec : ∀ i j, Decomp.Result (σ i j) h (L i j) (τ i j))
    (he : ∀ i j, Decomp.price (σ i j) (L i j) (τ i j) ≤ ε i)
    (hm : ∀ i a b, Hamming.d (U i (a+b)) (U i a * U i b) ≤ ε i)
    (hcomm : ∀ i j a, Hamming.defect (σ i j) (U i a) ≤ ε i)
    (hb : ∀ i j k, ∃ t, Hamming.d
      (U i (ρ i (kernelProj (V j) (W j) (axis k)))) (σ i j t) ≤ ε i) :
    let extra := chartCost n D Y label Q off ρ U σ h ε
    ∃ i, 0 < w i ∧ ∃ g : ∀ j, (Fin (width j) → ZMod (Fintype.card (G i))) → Bool,
      δ * torus Q width V off (Fintype.card (G i)) g ≤
      2^n * (C * (c * (𝔼 t, Test.pointLoss u S f (v t))) +
        ∑ j, w j * rankCost D Y label S f Q δ F extra j) := by
  intro extra
  obtain ⟨i,hi,_,hp⟩ := ranked n w D Y label S f u Q v hw ht hB h2 hd hd' hc hCov
    hsize hrel hC hmin hg hne hk hdom F extra
  obtain ⟨g,hg⟩ := ChartsRecovery.native (ρ i) (U i) (table n (D i) (label i)) width V W
    (σ i) (τ i) (L i) (fun a => (Q a).native.k) (fun a j => ((chart (Q a)).u j).2)
    off (inverseSlot Q (Y i)) (fun a z => (Q a).native.accept z = true)
    hh (hε i) hs (dec i) (he i) (hm i) (hcomm i) (hb i)
  rw [cost_eq] at hg
  have hn : 0 ≤ extra i := charge_nn _ _ _ _ _ _ _ _ hh (hε i)
  refine ⟨i,hi,g,le_trans ?_ hp⟩
  apply le_trans (mul_le_mul_of_nonneg_left hg hd.le)
  rw [mul_add]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (hd'.trans (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))) hn)

end LinearTest.BitGame.ExternalPorts
