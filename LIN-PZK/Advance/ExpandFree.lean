import Advance.ExpandCenter
import LinearTest.StabilitySequence
import LinearTest.StabilizerTransfer
import Recovery.MassSplice

/-! # Uniform repair of the central labels and concentration of the free locus -/
noncomputable section
namespace LinearTest.Expand
open Filter Hamming ExpanderMass Decomp Equiv Finset ChartsRecovery
open scoped Classical Topology BigOperators

namespace Marks
variable {J I Y : Type} [Fintype I] [Fintype Y] {s : I → Perm Y} {δ : ℝ}
    (M : Marks J I Y s δ)

theorem column (g : M.A) : Stability.defect M.V g ≤ δ := by
  apply expect_le univ_nonempty
  intro a _
  rw [← Stabilizer.density_fail]
  exact (show d (M.V a * M.V g) (M.V (a*g)) ≤ δ by
    rw [invariant.symm]; exact M.mul a g)

theorem fixed [Nonempty Y] (g : M.A) (hg : g ≠ 1) :
    density {x | M.V g x = x} ≤ δ := by
  have hs := M.sep g 1 hg
  rw [M.unit] at hs
  have he : {x | M.V g x = x} = ({x | M.V g x ≠ (1 : Perm Y) x} : Set Y)ᶜ := by
    ext; simp
  rw [he,density_compl]
  change 1 - d (M.V g) 1 ≤ δ
  linarith

theorem commute (i : I) (g : M.A) : d (M.V g * s i) (s i * M.V g) ≤ δ :=
  (single_le_sum (f := fun j => d (M.V g * s j) (s j * M.V g))
    (fun _ _ => invariant.nonneg _ _) (mem_univ i)).trans (M.defect g)

end Marks

section
variable {A X Y : Type} [Group A] (W : A →* Perm Y)

def locus := {y | Stabilizer.Free W y}

def freeAction : PanelRepair.Free A ↥(locus W) where
  act a x := ⟨W a x.val,Stabilizer.free_move W a x.val x.property⟩
  one x := Subtype.ext (by simp)
  mul a b x := Subtype.ext (by simp)
  inj x := by
    intro a b he
    have ht : W (b⁻¹*a) x.val = x.val := by
      rw [map_mul,map_inv,Perm.mul_apply,
        (show W a x.val = W b x.val from congrArg Subtype.val he),Perm.inv_apply_self]
    exact (inv_mul_eq_one.mp (x.property _ ht)).symm

theorem locus_stable (a : A) (x : Y) : x ∈ locus W ↔ W a x ∈ locus W := by
  refine ⟨Stabilizer.free_move W a x,?_⟩
  intro h
  have ht := Stabilizer.free_move W a⁻¹ (W a x) h
  rwa [map_inv,Perm.inv_apply_self] at ht

end

variable {J I : Type} [Fintype I] {X : ℕ → Type} [∀ i, Fintype (X i)]
    [∀ i, Nonempty (X i)] {δ : ℕ → ℝ} {σ : ∀ i, I → Perm (X i)}
    (M : ∀ i, Marks J I (X i) (σ i) (δ i))

theorem marks_repair {h : ℝ} (hh : 0 < h) (he : ∀ i, Expands (σ i) h)
    (hδ : Tendsto δ atTop (𝓝 0)) :
    ∃ (Y : ℕ → Type) (_ : ∀ i, Fintype (Y i)) (e : ∀ i, X i ↪ Y i)
      (W : ∀ i, (M i).A →* Perm (Y i)) (b : ℕ → ℝ),
      Tendsto (fun i => (Fintype.card (Y i) : ℝ) / Fintype.card (X i)) atTop (𝓝 1) ∧
      Tendsto b atTop (𝓝 0) ∧
      (∀ i a, (𝔼 x, Stability.fail (W i a (e i x)) (e i ((M i).V a x))) ≤ b i) ∧
      Tendsto (fun i => density {x | e i x ∉ locus (W i)}) atTop (𝓝 0) := by
  obtain ⟨Y,F,e,W,b,hY,hb,hw⟩ := Stability.uniform_sequence (fun i => (M i).V) δ
    (fun i => (M i).column) hδ
  let r := fun i => 2 * (Fintype.card I * (2*b i + δ i)) / h
  have hr : Tendsto r atTop (𝓝 0) := by
    simpa using ((((hb.const_mul 2).add hδ).const_mul (Fintype.card I : ℝ)).const_mul 2).div_const h
  have ht := (hb.add hδ).add hr
  rw [add_zero,add_zero] at ht
  refine ⟨Y,F,e,W,b,hY,hb,hw,squeeze_zero' (Eventually.of_forall fun i => density_nonneg _) ?_ hr⟩
  filter_upwards [ht.eventually_lt_const one_pos] with i hi
  have he' : {x | e i x ∉ locus (W i)} =
      ({x | Stabilizer.Free (W i) (e i x)} : Set (X i))ᶜ := rfl
  rw [he',density_compl]
  exact Stabilizer.free_old (W i) (e i) (M i).V (hw i) (σ i) hh (he i)
    (M i).fixed (M i).commute hi

end LinearTest.Expand
