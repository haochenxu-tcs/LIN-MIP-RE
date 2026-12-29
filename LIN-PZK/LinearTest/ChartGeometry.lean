import LinearTest.ChartTape
import LinearTest.Smooth

/-! # Deriving the geometric data for the finite recovery inequality -/
noncomputable section
namespace LinearTest.ChartsRecovery
open Filter Equiv Hamming Finset ExpanderMass Decomp
open scoped Topology Classical BigOperators

variable {I S Γ R : Type} [Group Γ] [Fintype I] [Fintype S] [Fintype R]
    {r : ℕ} {l : Filter ℕ} {X : ℕ → Type} [∀ i, Fintype (X i)]
    [∀ i, Nonempty (X i)] {σ : ∀ i, Γ → Perm (X i)}
    (a : R → Γ) (B : I → Subgroup Γ) (b : ∀ j, S → B j)

def gens (j : I) (k : S) : Γ := (b j k).val

theorem common_height [Countable Γ] (hp : ∀ j, RelativeT.Property (B j) ⊤)
    (hb : ∀ j, Subgroup.closure (Set.range (b j)) = ⊤) :
    ∃ h : ℝ, 0 < h ∧ ∀ j, ∃ c : ℝ, LocalSmooth (b j) c h := by
  choose c h _ hh hs using fun j => Smooth.smoothing (b j) (hp j) (hb j)
  cases isEmpty_or_nonempty I with
  | inl hi => exact ⟨1,one_pos,fun j => isEmptyElim j⟩
  | inr hi =>
    obtain ⟨u,_,hu⟩ := exists_min_image univ h univ_nonempty
    refine ⟨h u,hh u,fun j => ⟨c j,?_⟩⟩
    intro α hα
    obtain ⟨F,hF⟩ := hs j α hα
    exact ⟨F,fun Y _ τ s hg hk => hF _ τ s hg
      (hk.trans_le (mul_le_mul_of_nonneg_right (hu j (mem_univ _)) (density_nonneg _)))⟩

theorem envelope {E : Type} (F : Finset E) (f : E → ℕ → ℝ) (hf : ∀ j ∈ F, Tendsto (f j) l (𝓝 0)) :
    ∃ ε : ℕ → ℝ, Tendsto ε l (𝓝 0) ∧ (∀ i, 0 ≤ ε i) ∧ ∀ j ∈ F, ∀ i, f j i ≤ ε i := by
  refine ⟨fun i => ∑ j ∈ F, |f j i|,?_,fun _ => sum_nonneg fun _ _ => abs_nonneg _,?_⟩
  · simpa only [abs_zero,sum_const_zero] using tendsto_finset_sum F (fun j hj => (hf j hj).abs)
  · exact fun j hj i => (le_abs_self _).trans (single_le_sum
      (f := fun k => |f k i|) (fun _ _ => abs_nonneg _) hj)

theorem pair {a b : ℕ → ℝ} (ha : Tendsto a l (𝓝 0)) (hb : Tendsto b l (𝓝 0)) :
    ∃ e : ℕ → ℝ, Tendsto e l (𝓝 0) ∧ (∀ i, 0 ≤ e i) ∧ (∀ i, a i ≤ e i) ∧ ∀ i, b i ≤ e i :=
  ⟨fun i => |a i|+|b i|,by simpa using ha.abs.add hb.abs,
    fun _ => add_nonneg (abs_nonneg _) (abs_nonneg _),
    fun _ => (le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _)),
    fun _ => (le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))⟩

variable {A : ℕ → Type} [∀ i, AddCommGroup (A i)] [∀ i, Fintype (A i)]
    (U : ∀ i, A i → Perm (X i))

theorem charts [Countable Γ] (hp : ∀ j, RelativeT.Property (B j) ⊤)
    (hb : ∀ j, Subgroup.closure (Set.range (b j)) = ⊤)
    (ha : Subgroup.closure (Set.range a) = ⊤) (hm : Model σ l)
    {δ : ℕ → ℝ} (hd : Tendsto δ l (𝓝 0)) (hu : ∀ i x, defect (σ i ∘ a) (U i x) ≤ δ i) :
    ∃ (h : ℝ) (K : ∀ i, I → Finset (Set (X i))) (τ : ∀ i, I → S → Perm (X i)) (ε : ℕ → ℝ),
      0 < h ∧ Tendsto ε l (𝓝 0) ∧
      (∀ i j, Result (σ i ∘ gens B b j) h (K i j) (τ i j)) ∧
      (∀ i j, price (σ i ∘ gens B b j) (K i j) (τ i j) ≤ ε i) ∧
      ∀ i j x, defect (σ i ∘ gens B b j) (U i x) ≤ ε i := by
  obtain ⟨h,hh,hs⟩ := common_height B b hp hb
  choose c hs using hs
  choose K τ hK ht using fun j => sofic_decomposition (b j) (fun i => σ i ∘ (B j).subtype)
    (hs j) hh (Model.restrict σ hm _)
  choose η hη _ hcomm using fun j => uniform_subgroup a ha hm (gens B b j) U hd hu
  obtain ⟨e,he,_,hcost⟩ := envelope univ (fun j i =>
    price (σ i ∘ gens B b j) (K j i) (τ j i)) (fun j _ => ht j)
  obtain ⟨t,ht',_,hctrl⟩ := envelope univ η (fun j _ => hη j)
  obtain ⟨ε,hε,_,h1,h2⟩ := pair he ht'
  exact ⟨h/4,fun i j => K j i,fun i j => τ j i,ε,by positivity,hε,
    fun i j => hK j i,fun i j => (hcost j (mem_univ _) i).trans (h1 i),
    fun i j x => (hcomm j i x).trans ((hctrl j (mem_univ _) i).trans (h2 i))⟩

end LinearTest.ChartsRecovery
