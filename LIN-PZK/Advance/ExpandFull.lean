import Advance.ExpandOutput
import Advance.LocalPadding

/-! # Both embeddings have full limiting range and arrows agree there -/
noncomputable section
namespace LinearTest.Expand.Ready
open Filter ExpanderMass Equiv Finset PanelRepair Pruning
open scoped Classical Topology BigOperators

variable {J I : Type} [Fintype I] {X : ℕ → Type} [∀ i, Fintype (X i)]
    {δ : ℕ → ℝ} {σ : ∀ i, I → Perm (X i)}
    {M : ∀ i, Marks J I (X i) (σ i) (δ i)} {h : ℝ} {k : ℕ}
    (R : Ready M h k)

abbrev z (n : ℕ) : ↥(R.Y n) ↪ R.Z n := Function.Embedding.subtype (· ∈ R.Y n)

theorem fullRange : FullRange R.e := by
  have ht := (R.ratio.inv₀ one_ne_zero).const_sub 1
  rw [inv_one,sub_self] at ht
  apply ht.congr'
  filter_upwards with n
  haveI : Nonempty (R.Z n) := ⟨(R.ne n).choose⟩
  have he : points (Set.range (R.e n)) = univ.image (R.e n) := by ext; simp
  rw [density_compl,density,he,card_image_of_injective _ (R.e n).injective,card_univ,inv_div]

theorem subRange : FullRange R.z := by
  have ht := R.cover.const_sub 1
  rw [sub_self] at ht
  apply ht.congr'
  filter_upwards with n
  haveI : Nonempty (R.Z n) := ⟨(R.ne n).choose⟩
  have he : Set.range (R.z n) = R.Y n := by
    ext x
    exact ⟨fun ⟨y,e⟩ => e ▸ y.property,fun hx => ⟨⟨x,hx⟩,rfl⟩⟩
  rw [he,density_compl]

theorem close (j : I) : PanelEdits.Close R.e (fun n => Perm.ofSubtype (R.τ n j))
    (fun n => σ (n+k) j) := by
  refine squeeze_zero (fun _ => PanelEdits.cost_nn _ _ _) (fun n => Decomp.mono ?_) (R.edit j)
  rintro x hx ⟨hy,he⟩
  apply hx
  rw [Perm.ofSubtype_apply_of_mem _ hy]
  exact he

theorem closeMark (a : ∀ n, (M (n+k)).A) :
    PanelEdits.Close R.e (fun n => Perm.ofSubtype ((R.act n).perm (a n)))
      (fun n => (M (n+k)).V (a n)) := by
  refine squeeze_zero (fun _ => PanelEdits.cost_nn _ _ _) (fun n => Decomp.mono ?_) (R.marks a)
  rintro x hx ⟨hy,he⟩
  apply hx
  rw [Perm.ofSubtype_apply_of_mem _ hy]
  exact he

end LinearTest.Expand.Ready
