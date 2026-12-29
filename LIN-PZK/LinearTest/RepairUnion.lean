import LinearTest.RepairComponent
import LinearTest.StarParams

/-!
# Simultaneous correction of the retained components

The parameters are uniform over all finite chart dimensions, all
components, and all invariant mass floors. The mass floor is only used
to pass from each component to the whole union. The weights may be in
original units, so their sum need not be exactly one.
-/
noncomputable section
namespace LinearTest.Repair
open Finset Star Flags Chart Filter
open scoped BigOperators Classical

variable {K T : Type} [Field K] [Fintype T]

def Correct (D : Submodule K (T → K)) (r : (T → K) → ℝ) (B : ℕ) (δ : ℝ) : Prop :=
  (∀ f, 0 ≤ r f) ∧
  (∀ f ∈ D, f ≠ 0 → δ ≤ 𝔼 t, ind (f t ≠ 0)) ∧
  ∀ f, r f < tol/1024 → ∃ g ∈ D, (𝔼 t, ind (g t ≠ f t)) ≤ (1 + 2*(B:ℝ)) * r f

def lower (γ η : ℝ) := (1/2) * (1/2 - beta γ η/(1-beta γ η))

theorem component_eventual (m : ℕ) :
    ∃ v η : ℝ, 0 < η ∧ 0 < v ∧ v + η < tol ∧
      ∀ᶠ p : ℕ in atTop, Pruning.Feasible m tol v η p ∧
        1/5 ≤ lower (1/Real.sqrt p) η ∧
        ∀ [Fact p.Prime] {F V E T : Type} [Fintype F] [Fintype V]
          [Fintype E] [Fintype T] [Nonempty F] (G : Flags F V E T)
          (L : V → Submodule (ZMod p) (T → ZMod p)) (P : E → Submodule (ZMod p) (T → ZMod p))
          (B : ℕ), G.Atlas L P η → G.Full → G.Six → G.Connected →
            (∀ v, (G.star v).card ≤ B) →
            Correct (G.code L) (G.reject L) B (lower (1/Real.sqrt p) η) := by
  obtain ⟨v,η,he,hv,ht,h⟩ := Chart.eventual m
  refine ⟨v,η,he,hv,ht,?_⟩
  filter_upwards [h] with p h'
  obtain ⟨hf,hp,hg,hg',hb⟩ := h'
  have he' : η < 1 := by unfold tol at ht;linarith only [hv,ht]
  have hb' : beta (1/Real.sqrt p) η < 1/16 := hf.2.2.1
  refine ⟨hf,?_,?_⟩
  · have hh : beta (1/Real.sqrt p) η / (1 - beta (1/Real.sqrt p) η) ≤ 1/10 := by
      apply (div_le_iff₀ (by linarith only [hb'] : 0 < 1 - beta (1/Real.sqrt p) η)).mpr
      linarith only [hb']
    unfold lower
    linarith only [hh]
  · intro inst F V E T fF fV fE fT nF G L P B ha hfull hs hc hB
    exact ⟨fun _ => expect_nonneg fun _ _ => (ind_mem _).1,
      G.component ha hp hg hg' he.le he' hb hb' hf.2.2.2.1 hfull hs hc hB⟩

section Union

variable {I : Type} {S : I → Type} (D : ∀ i, Submodule K (S i → K))

def productCode : Submodule K (∀ i, S i → K) where
  carrier := {f | ∀ i, f i ∈ D i}
  zero_mem' := fun i => (D i).zero_mem
  add_mem' := fun hf hg i => (D i).add_mem (hf i) (hg i)
  smul_mem' := fun r _ hf i => (D i).smul_mem r (hf i)

variable [Fintype I] [∀ i, Fintype (S i)]
variable (r : ∀ i, (S i → K) → ℝ) (μ : I → ℝ) {B : ℕ} {δ q : ℝ}

def rejection (f : ∀ i, S i → K) := ∑ i, μ i * r i (f i)

def mass (f : ∀ i, S i → K) := ∑ i, μ i * 𝔼 t, ind (f i t ≠ 0)

theorem product_distance (h : ∀ i, Correct (D i) (r i) B δ)
    (hd : 0 ≤ δ) (hq : 0 < q) (hm : ∀ i, 1/(2*q) ≤ μ i)
    {f : ∀ i, S i → K} (hf : f ∈ productCode D) (hn : f ≠ 0) :
    δ / (2*q) ≤ mass μ f := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  have hμ (j) : 0 ≤ μ j := le_trans (by positivity) (hm j)
  have h₁ := (h i).2.1 _ (hf i) hi
  have h₂ := mul_le_mul (hm i) h₁ hd (hμ i)
  rw [one_div,inv_mul_eq_div] at h₂
  exact h₂.trans (single_le_sum (f := fun j => μ j * 𝔼 t, ind (f j t ≠ 0))
    (fun j _ => mul_nonneg (hμ j) (expect_nonneg fun _ _ => (ind_mem _).1)) (mem_univ i))

theorem product_repair (h : ∀ i, Correct (D i) (r i) B δ)
    (hq : 0 < q) (hm : ∀ i, 1/(2*q) ≤ μ i)
    (f : ∀ i, S i → K) (hf : rejection r μ f < (tol/1024)/(2*q)) :
    ∃ g ∈ productCode D, mass μ (g-f) ≤ (1+2*(B:ℝ)) * rejection r μ f := by
  have hμ (j) : 0 ≤ μ j := le_trans (by positivity) (hm j)
  have hh (i : I) : r i (f i) < tol/1024 := by
    have h₁ : μ i * r i (f i) ≤ rejection r μ f :=
      single_le_sum (f:=fun j => μ j * r j (f j))
        (fun j _ => mul_nonneg (hμ j) ((h j).1 _)) (mem_univ i)
    have h₂ := (mul_le_mul_of_nonneg_right (hm i) ((h i).1 (f i))).trans_lt (h₁.trans_lt hf)
    rw [one_div,inv_mul_eq_div] at h₂
    exact (div_lt_div_iff_of_pos_right (by positivity : 0 < 2*q)).mp h₂
  choose g hg hg' using fun i => (h i).2.2 (f i) (hh i)
  refine ⟨g,hg,?_⟩
  unfold mass rejection
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  simp only [Pi.sub_apply,sub_ne_zero]
  rw [mul_left_comm (1+2*(B:ℝ))]
  exact mul_le_mul_of_nonneg_left (hg' i) (hμ i)

end Union
end LinearTest.Repair
