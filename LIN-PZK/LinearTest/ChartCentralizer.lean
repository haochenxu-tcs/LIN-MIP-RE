import LinearTest.ChartTranslations

/-! # Centralizing a generating family suffices for all fixed subgroup words -/
noncomputable section
namespace LinearTest.ChartsRecovery
open Filter Equiv Hamming Finset
open scoped Topology Classical

variable {Γ I J : Type} [Group Γ] [Fintype I] [Fintype J]
    {X : ℕ → Type} [∀ i, Fintype (X i)] {l : Filter ℕ}
    {σ : ∀ i, Γ → Perm (X i)} {V : ∀ i, Perm (X i)}

theorem Model.one (hm : Model σ l) : Close l (fun i => σ i 1) (fun _ => 1) :=
  one_close (by simpa using hm 1 1)

theorem Model.inv (hm : Model σ l) (g : Γ) :
    Close l (fun i => σ i (g⁻¹)) (fun i => (σ i g)⁻¹) := by
  apply Close.cancel (c := fun i => σ i g)
  simp only [inv_mul_cancel]
  exact (hm g⁻¹ g).trans (by rw [inv_mul_cancel]; exact hm.one)

theorem fixed_close (V : ∀ i, Perm (X i)) : Close l V V :=
  Close.eventual (Eventually.of_forall fun _ => rfl)

def Centralizes (l : Filter ℕ) (V W : ∀ i, Perm (X i)) :=
  Close l (fun i => V i * W i) (fun i => W i * V i)

variable {W W' : ∀ i, Perm (X i)}

theorem Centralizes.change (h : Centralizes l V W) (hw : Close l W W') :
    Centralizes l V W' :=
  ((fixed_close V).mul hw.symm).trans (Close.trans h (hw.mul (fixed_close V)))

theorem Centralizes.mul (h : Centralizes l V W) (h' : Centralizes l V W') :
    Centralizes l V (fun i => W i * W' i) := by
  have hl := Close.mul h (fixed_close W')
  have hr := Close.mul (fixed_close W) h'
  simp only [mul_assoc] at hl hr
  simpa only [Centralizes,mul_assoc] using hl.trans hr

theorem Centralizes.inv (h : Centralizes l V W) :
    Centralizes l V (fun i => (W i)⁻¹) := by
  unfold Centralizes at *
  apply Close.cancel (c := W)
  have hr := Close.mul (fixed_close (fun i => (W i)⁻¹)) h.symm
  simpa only [← mul_assoc,inv_mul_cancel,one_mul,inv_mul_cancel_right,
    inv_mul_cancel_left] using hr

theorem from_generators (a : I → Γ) (ha : Subgroup.closure (Set.range a) = ⊤)
    (hm : Model σ l) (hV : Tendsto (fun i => defect (σ i ∘ a) (V i)) l (𝓝 0)) :
    ∀ g, Centralizes l V (fun i => σ i g) := by
  let D : Subgroup Γ := {
    carrier := {g | Centralizes l V (fun i => σ i g)}
    one_mem' := Centralizes.change (W := fun _ => 1) (by
      simp only [Centralizes,mul_one,one_mul]; exact fixed_close _) hm.one.symm
    mul_mem' := fun {x y} hx hy => (Centralizes.mul hx hy).change (hm x y)
    inv_mem' := fun {x} hx => (Centralizes.inv hx).change (hm.inv x).symm }
  have hd : Subgroup.closure (Set.range a) ≤ D := by
    apply (Subgroup.closure_le D).mpr
    rintro _ ⟨j,rfl⟩
    exact close_bound hV fun i => single_le_sum
      (f := fun k => d (V i * σ i (a k)) (σ i (a k) * V i))
      (fun _ _ => invariant.nonneg ..) (mem_univ j)
  rw [ha] at hd
  exact fun g => hd (Subgroup.mem_top g)

theorem uniform_subgroup (a : I → Γ) (ha : Subgroup.closure (Set.range a) = ⊤)
    (hm : Model σ l) (b : J → Γ) {A : ℕ → Type} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (u : ∀ i, A i → Perm (X i)) {δ : ℕ → ℝ} (hd : Tendsto δ l (𝓝 0))
    (hu : ∀ i x, defect (σ i ∘ a) (u i x) ≤ δ i) :
    ∃ ε : ℕ → ℝ, Tendsto ε l (𝓝 0) ∧ (∀ i, 0 ≤ ε i) ∧
      ∀ i x, defect (σ i ∘ b) (u i x) ≤ ε i := by
  choose t _ ht using fun i =>
    exists_max_image univ (fun x => defect (σ i ∘ b) (u i x)) univ_nonempty
  have hv := squeeze_zero (fun i => defect_nonneg _ _) (fun i => hu i (t i)) hd
  refine ⟨fun i => defect (σ i ∘ b) (u i (t i)),?_,fun _ => defect_nonneg _ _,
    fun i x => ht i x (mem_univ _)⟩
  exact defect_tends b σ fun k => from_generators a ha hm hv (b k)

end LinearTest.ChartsRecovery
