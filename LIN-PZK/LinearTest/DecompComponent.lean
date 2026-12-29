import LinearTest.DecompMean
import LinearTest.DecompExtend

/-! # An expanding component retaining countably many tests (P following J.2)
After extending the generator edits to group elements, include their
discrepancies and multiplication failures among the vertex statistics.
The resulting embedding need only intertwine the maps asymptotically.
-/
noncomputable section
namespace LinearTest.Decomp
open Hamming ExpanderMass Filter Equiv Finset
open scoped Classical Topology BigOperators

def mismatch {X : Type} (p q : Perm X) (x : X) : ℝ := if p x ≠ q x then 1 else 0

theorem mismatch_nn {X : Type} (p q : Perm X) (x : X) : 0 ≤ mismatch p q x := by
  unfold mismatch
  split <;> norm_num

theorem mismatch_mean {X Y : Type} [Fintype Y] (p q : Perm X) (e : Y → X) :
    (𝔼 y, mismatch p q (e y)) = density {y | p (e y) ≠ q (e y)} := by
  rw [expect_eq_sum_div_card,card_univ,density]
  simp only [mismatch,sum_boole,points,Set.mem_setOf_eq]
  congr 3
  ext
  simp

theorem subtype_d {X : Type} (A : Set X) [Fintype A] (p q r : Perm X)
    (hp : ∀ x, x ∈ A ↔ p x ∈ A) (hq : ∀ x, x ∈ A ↔ q x ∈ A)
    (hr : ∀ x, x ∈ A ↔ r x ∈ A) :
    (𝔼 y : A, mismatch (p * q) r y) =
    d (p.subtypePerm hp * q.subtypePerm hq) (r.subtypePerm hr) := by
  refine (mismatch_mean (p*q) r (Subtype.val : A → X)).trans ?_
  apply congrArg density
  ext y
  exact not_congr (Subtype.ext_iff (a1 := (p.subtypePerm hp * q.subtypePerm hq) y)
    (a2 := r.subtypePerm hr y)).symm

variable {Γ I J : Type} [Group Γ] [Countable Γ] [Fintype I] [Countable J]
    {X : ℕ → Type} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    {l : Filter ℕ} {c h : ℝ}

set_option maxHeartbeats 600000 in
theorem component (a : I → Γ) (σ : ∀ i, Γ → Perm (X i))
    (hs : LocalSmooth a c h) (hh : 0 < h) (ha : Subgroup.closure (Set.range a) = ⊤)
    (hm : ∀ g k : Γ, Tendsto (fun i => d (σ i g * σ i k) (σ i (g*k))) l (𝓝 0))
    (hl : l ≤ atTop) (F : J → ∀ i, X i → ℝ) (hn : ∀ j i x, 0 ≤ F j i x)
    (hf : ∀ j, Tendsto (fun i => 𝔼 x, F j i x) l (𝓝 0)) :
    ∃ (Y : ℕ → Type) (_ : ∀ i, Fintype (Y i)) (_ : ∀ i, Nonempty (Y i))
      (τ : ∀ i, Γ → Perm (Y i)) (e : ∀ i, Y i ↪ X i),
      (∀ᶠ i in l, Expands (τ i ∘ a) (h/4)) ∧
      (∀ g k : Γ, Tendsto (fun i => d (τ i g * τ i k) (τ i (g*k))) l (𝓝 0)) ∧
      (∀ g, Tendsto (fun i => density {y | σ i g (e i y) ≠ e i (τ i g y)}) l (𝓝 0)) ∧
      ∀ j, Tendsto (fun i => 𝔼 y, F j i (e i y)) l (𝓝 0) := by
  obtain ⟨K,ρ,hR,hp⟩ := sofic_decomposition a σ hs hh hm
  obtain ⟨π,hr,hb,ha',hm'⟩ := extend ha hm hR hp
  have hmiss : Tendsto (fun i => density (missing (K i))) l (𝓝 0) := by
    refine squeeze_zero (fun _ => density_nonneg _) (fun i => ?_) hp
    exact le_add_of_nonneg_right (sum_nonneg (fun _ _ => density_nonneg _))
  let D : J ⊕ Γ ⊕ (Γ × Γ) → ∀ i, X i → ℝ := Sum.elim F (Sum.elim
    (fun g i => mismatch (σ i g) (π i g))
    (fun g i => mismatch (π i g.1 * π i g.2) (π i (g.1*g.2))))
  have hd : ∀ k i x, 0 ≤ D k i x := by
    rintro (j|g|g) i x
    · exact hn _ _ _
    · exact mismatch_nn _ _ _
    · exact mismatch_nn _ _ _
  have ht : ∀ k, Tendsto (fun i => 𝔼 x, D k i x) l (𝓝 0) := by
    rintro (j|g|g)
    · exact hf j
    · exact (show Tendsto (fun i => d (σ i g) (π i g)) l (𝓝 0) from hb g).congr'
        (Eventually.of_forall fun i => (mismatch_mean (σ i g) (π i g) id).symm)
    · exact (hm' g.1 g.2).congr' (Eventually.of_forall fun i =>
        (mismatch_mean (π i g.1 * π i g.2) (π i (g.1*g.2)) id).symm)
  obtain ⟨A,hA,hA',he,hf'⟩ := select_cell hl K (fun i => (hR i).disj) (fun i => (hR i).ne)
    hmiss D hd ht
  have hu (i) (g : Γ) (x : X i) : x ∈ A i ↔ π i g x ∈ A i := by
    rcases hA' i with h|h
    · exact hr g i _ h x
    · rw [h];simp
  let τ : ∀ i, Γ → Perm (A i) := fun i g => (π i g).subtypePerm (hu i g)
  let e : ∀ i, A i ↪ X i := fun _ => ⟨Subtype.val,Subtype.val_injective⟩
  refine ⟨fun i => A i,fun _ => inferInstance,fun i => (hA i).to_subtype,τ,e,?_,?_,?_,
    fun j => hf' (.inl j)⟩
  · filter_upwards [he] with i hi
    have ht' : τ i ∘ a = fun j => (ρ i j).subtypePerm ((hR i).stable _ hi j) := by
      funext j
      ext x
      exact congrArg (fun p : Perm (X i) => p x) (congrFun (ha' i) j)
    rw [ht']
    exact (hR i).expand _ hi
  · intro g k
    exact (hf' (.inr (.inr (g,k)))).congr' (Eventually.of_forall fun i =>
      subtype_d (A i) (π i g) (π i k) (π i (g*k)) (hu i g) (hu i k) (hu i (g*k)))
  · intro g
    exact (hf' (.inr (.inl g))).congr' (Eventually.of_forall fun i =>
      mismatch_mean (σ i g) (π i g) (e i))

end LinearTest.Decomp
