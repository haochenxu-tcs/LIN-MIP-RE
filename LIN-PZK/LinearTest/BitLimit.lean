import LinearTest.BitMean

/-!
# Vanishing ordinary rejection on one finite framed chart per instance

The probability hypothesis compares only the actual laws of the tests
before assigning any point actions or field values. Each query may have
its own arity, with no independence requirement on the translations.
The decoded table does not depend on the query family.
-/
noncomputable section
namespace LinearTest.BitGame
open Character Equiv Parity Finset Filter
open scoped BigOperators Classical Topology

section Law
variable {M J E R T : Type} [Fintype R] [Fintype T]
    (p : ℕ) (Q : R → Probe M J) (v : T → Test (Name M J E))

def branch (a : R) (z : Bits (Q a).k) : Test (Name M J E) :=
  emit p (.query (Q a).u (Q a).accept z)

def Dominates (c : ℝ) : Prop :=
  ∀ w, (𝔼 a, 𝔼 z, if branch p Q a z = w then (1:ℝ) else 0) ≤
    c * (𝔼 t, if v t = w then (1:ℝ) else 0)

theorem dominated {c : ℝ} (h : Dominates p Q v c)
    (F : Test (Name M J E) → ℝ) (hf : ∀ w, 0 ≤ F w) :
    (𝔼 a, 𝔼 z, F (branch p Q a z)) ≤ c * (𝔼 t, F (v t)) := by
  let s : Finset (Test (Name M J E)) :=
    univ.image (fun i : Σ a, Bits (Q a).k => branch p Q i.1 i.2) ∪ univ.image v
  let G := fun w : Test (Name M J E) => ∑ u ∈ s, (if w = u then (1:ℝ) else 0) * F u
  have he (w) (hw : w ∈ s) : G w = F w := by simp [G,ite_mul,hw]
  have hq (a z) : F (branch p Q a z) = G (branch p Q a z) := (he _ (mem_union_left _
    (mem_image.mpr ⟨⟨a,z⟩,mem_univ _,rfl⟩))).symm
  have hv (t) : F (v t) = G (v t) :=
    (he _ (mem_union_right _ (mem_image_of_mem v (mem_univ t)))).symm
  simp only [hq,hv,G,expect_sum_comm,← expect_mul,mul_sum,← mul_assoc]
  exact sum_le_sum (fun w _ => mul_le_mul_of_nonneg_right (h w) (hf w))

end Law

section Sequence
variable {M J E R T X A B : ℕ → Type}
  [∀ i, Fintype (R i)] [∀ i, Nonempty (R i)] [∀ i, Fintype (T i)]
  [∀ i, Fintype (X i)] [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
  [∀ i, CommGroup (B i)] [∀ i, Fintype (B i)]
  {r : ∀ i, A i → ℕ} {p : ℕ} [Fact p.Prime] {δ C c : ℝ} {l : Filter ℕ}

theorem sequence (n : ℕ)
    (D : ∀ i, X i → Patch (Atom.Pt (r i)) (B i) p)
    (Y : ∀ i, M i → Perm (X i)) (label : ∀ i, J i → X i → B i)
    (S : ∀ i, Name (M i) (J i) (E i) → Perm (Atom.Pt (r i)))
    (f : ∀ i, A i → ZMod p) (useRaw : ∀ i, Test.W (Name (M i) (J i) (E i)) → Bool)
    (Q : ∀ i, R i → Probe (M i) (J i)) (v : ∀ i, T i → Test (Name (M i) (J i) (E i)))
    (hB : ∀ i, ∀ a : B i, a*a=1) (h2 : (2 : ZMod p) ≠ 0)
    (hd : 0 < δ) (hd' : δ ≤ 1) (hCov : ∀ i, Coverage (D i) C)
    (hsize : ∀ i x, 0 < (D i x).size) (hrel : ∀ i x, δ * (D i x).size ≤ (D i x).d)
    (hC : ∀ i x, Invariant (pull _ (D i x).τ) (D i x).code)
    (hmin : ∀ i x, Minimum (D i x).code (D i x).d)
    (hg : ∀ i x, (D i x).g ∈ (D i x).code) (hne : ∀ i x, (D i x).g ≠ 0)
    (hk : ∀ i a, (Q i a).k ≤ n) (hdom : ∀ i, Dominates p (Q i) (v i) c)
    (hp : Tendsto (fun i => 𝔼 z, Test.pointLoss (useRaw i) (S i) (f i) (v i z)) l (𝓝 0))
    (hr : Tendsto (fun i => repairMean (D i) (f i)) l (𝓝 0))
    (ht : Tendsto (fun i => 𝔼 a, displacement (D i) (Y i) (label i) (S i) (Q i a)) l (𝓝 0))
    (hm : Tendsto (fun i => 𝔼 a, discrepancy n (D i) (Y i) (Q i a)) l (𝓝 0)) :
    Tendsto (fun i => 𝔼 a, 𝔼 x, reject (Y i) (table n (D i) (label i)) (Q i a) x) l (𝓝 0) := by
  have htrial : Tendsto (fun i => 𝔼 a, 𝔼 z, trial (S i) (f i) (useRaw i) (Q i a) z) l (𝓝 0) := by
    apply squeeze_zero
      (fun i => expect_nonneg fun a _ => expect_nonneg fun z _ => Test.pointLoss_nn _ _ _ _)
      (fun i => dominated p (Q i) (v i) (hdom i) (Test.pointLoss (useRaw i) (S i) (f i))
        (Test.pointLoss_nn _ _ _))
    simpa only [mul_zero] using hp.const_mul c
  have hlim := ((((htrial.const_mul C).add (hr.add ht)).const_mul ((2:ℝ)^n)).add hm).div_const δ
  simp only [mul_zero,zero_add,zero_div] at hlim
  refine squeeze_zero
    (fun i => expect_nonneg fun a _ => expect_nonneg fun x _ => reject_nn _ _ _ _) (fun i => ?_) hlim
  rw [le_div_iff₀ hd,mul_comm]
  exact joint_mean n (D i) (Y i) (label i) (S i) (f i) (useRaw i) (hB i) h2 hd' (hCov i)
    (hsize i) (hrel i) (hC i) (hmin i) (hg i) (hne i) (Q i) (hk i)

end Sequence
end LinearTest.BitGame
