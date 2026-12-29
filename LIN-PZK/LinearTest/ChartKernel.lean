import LinearTest.ChartGeometry

/-! # Stability of edited parts under arbitrary fixed subgroup elements -/
noncomputable section
namespace LinearTest.ChartsRecovery
open Filter Equiv Hamming Finset ExpanderMass Decomp
open scoped Topology Classical BigOperators

variable {S Γ : Type} [Group Γ] [Fintype S] {l : Filter ℕ}
    {X : ℕ → Type} [∀ i, Fintype (X i)]
    {σ : ∀ i, Γ → Perm (X i)} {K : ∀ i, Finset (Set (X i))} {τ : ∀ i, S → Perm (X i)}

def Preserves (K : ∀ i, Finset (Set (X i))) (V : ∀ i, Perm (X i)) :=
  ∀ i x, part (K i) (V i x) = part (K i) x

theorem preserve_word (a : S → Γ) (ha : Subgroup.closure (Set.range a) = ⊤) (hm : Model σ l)
    {h : ℝ} (dec : ∀ i, Result (σ i ∘ a) h (K i) (τ i))
    (he : Tendsto (fun i => price (σ i ∘ a) (K i) (τ i)) l (𝓝 0)) :
    ∀ g, ∃ V, Close l (fun i => σ i g) V ∧ Preserves K V := by
  let D : Subgroup Γ := {
    carrier := {g | ∃ V, Close l (fun i => σ i g) V ∧ Preserves K V}
    one_mem' := ⟨_,hm.one,fun _ _ => rfl⟩
    mul_mem' := by
      rintro g k ⟨V,hV,pV⟩ ⟨W,hW,pW⟩
      exact ⟨_,(hm g k).symm.trans (hV.mul hW),
        fun i x => (pV i (W i x)).trans (pW i x)⟩
    inv_mem' := by
      rintro g ⟨V,hV,pV⟩
      refine ⟨_,(hm.inv g).trans hV.inv,fun i x => ?_⟩
      simpa using (pV i ((V i)⁻¹ x)).symm }
  have hd : Subgroup.closure (Set.range a) ≤ D := by
    apply (Subgroup.closure_le D).mpr
    rintro _ ⟨j,rfl⟩
    exact ⟨fun i => τ i j, close_bound he (fun i => edit_one (σ i ∘ a) _ _ j),
      fun i x => part_stable (dec i) j x⟩
  rw [ha] at hd
  exact fun g => hd (Subgroup.mem_top g)

theorem preserve_limit (a : S → Γ) (ha : Subgroup.closure (Set.range a) = ⊤) (hm : Model σ l)
    {h : ℝ} (dec : ∀ i, Result (σ i ∘ a) h (K i) (τ i))
    {ε : ℕ → ℝ} (hε : Tendsto ε l (𝓝 0))
    (he : ∀ i, price (σ i ∘ a) (K i) (τ i) ≤ ε i)
    (g : Γ) (U : ∀ i, Perm (X i)) (hU : Close l U (fun i => σ i g)) :
    Tendsto (fun i => rate (fun x => part (K i) (U i x) = part (K i) x)) l (𝓝 0) := by
  have hn (i) : 0 ≤ price (σ i ∘ a) (K i) (τ i) :=
    add_nonneg (density_nonneg _) (sum_nonneg fun _ _ => density_nonneg _)
  obtain ⟨V,hV,pV⟩ := preserve_word a ha hm dec (squeeze_zero hn he hε) g
  refine squeeze_zero (fun _ => rate_nonneg _) (fun i => ?_) (show Tendsto
    (fun i => d (U i) (V i)) l (𝓝 0) from hU.trans hV)
  rw [← rate_d]
  exact rate_mono fun x hx => (congrArg (part (K i)) hx).trans (pV i x)

end LinearTest.ChartsRecovery
