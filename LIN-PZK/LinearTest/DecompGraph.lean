import LinearTest.DecompLocal
import LinearTest.GraphImprovement

/-! # Diagonal permutation graphs in P J.3
A subset of a permutation graph is measured in units of the original
space, even when we apply the local lemma in the product space.
-/
noncomputable section
namespace LinearTest.Decomp
open Hamming ExpanderMass Filter Equiv Finset
open scoped Classical symmDiff Topology

variable {I X : Type} [Fintype X] [Fintype I] [Nonempty X]

def diagPerm (s : Perm X) : Perm (X × X) := s.prodCongr s

omit [Nonempty X] in
theorem pull_perm (b : Perm X) (A : Set X) : density (b ⁻¹' A) = density A := by
  unfold density
  rw [card_bijective b b.bijective (s := points (b ⁻¹' A)) (t := points A)
    (fun x => by simp)]

omit [Nonempty X] in
theorem cut_difference (σ : I → Perm X) {T U : Set X} (ht : T ⊆ U) :
    cut σ T ≤ cut σ U + Fintype.card I * density (U \ T) := by
  have hi (i : I) : density (boundary (σ i) T) ≤
      density (boundary (σ i) U) + density (U \ T) := by
    rw [← pull_perm (σ i) (U \ T)]
    apply density_union_bound
    intro x hx
    by_cases hy : σ i x ∈ U
    · exact Or.inr ⟨hy,hx.2⟩
    · exact Or.inl ⟨ht hx.1,hy⟩
  simpa [cut,sum_add_distrib] using sum_le_sum (s := univ) (fun i _ => hi i)

omit [Nonempty X] in
theorem density_edge (p : Perm X) (U : Set X) :
    density (U ∆ (p ⁻¹' U)) = 2 * density (boundary p U) := by
  have he : U ∆ (p ⁻¹' U) = boundary p U ∪ boundary p Uᶜ := by
    ext x
    simp only [Set.mem_symmDiff,Set.mem_union,Set.mem_diff,Set.mem_preimage,
      Set.mem_compl_iff,boundary]
    tauto
  have hd : Disjoint (boundary p U) (boundary p Uᶜ) :=
    Set.disjoint_left.mpr fun _ hx hy => hy.1 hx.1
  rw [he,density_union hd,edge_balance U p,two_mul]

theorem edits_scale (U V : Set (X × X)) :
    edits U V = density (U ∆ V) * Fintype.card X := by
  rw [edits,density,Fintype.card_prod,Nat.cast_mul]
  have hn : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp
  rw [mul_assoc]

theorem diagonalError_eq (σ : I → Perm X) (U : Set (X × X)) :
    diagonalError σ U = 2 * (cut (diagPerm ∘ σ) U * Fintype.card X) := by
  rw [diagonalError,cut,sum_mul,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [edits_scale]
  change density (U ∆ (diagPerm (σ i) ⁻¹' U)) * _ = _
  rw [density_edge,mul_assoc]
  rfl

def slice (b : Perm X) (A : Set X) : Set (X × X) := {p | p.1 ∈ A ∧ b p.1 = p.2}

theorem slice_mass (b : Perm X) (A : Set X) :
    density (slice b A) * Fintype.card X = density A := by
  let f : X → X × X := fun x => (x,b x)
  have hf : Function.Injective f := fun _ _ h => congrArg Prod.fst h
  have he : points (slice b A) = (points A).image f := by
    ext ⟨x,y⟩
    simp [slice,f]
  have hn : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [density,he,card_image_of_injective _ hf,density,Fintype.card_prod,Nat.cast_mul]
  field_simp
  rw [mul_assoc]

theorem graph_mass (b : Perm X) : density (graph b) * Fintype.card X = 1 := by
  have he : graph b = slice b Set.univ := by ext; simp [graph,slice]
  have hn : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [he,slice_mass]
  simp [density,points,hn]

theorem graph_cut (σ : I → Perm X) (b : Perm X) :
    cut (diagPerm ∘ σ) (graph b) * Fintype.card X = defect σ b := by
  rw [cut,sum_mul,defect]
  apply sum_congr rfl
  intro i _
  have he : boundary (diagPerm (σ i)) (graph b) =
      slice b {x | (b * σ i) x ≠ (σ i * b) x} := by
    ext ⟨x,y⟩
    change b x = y ∧ ¬ b (σ i x) = σ i y ↔ b (σ i x) ≠ σ i (b x) ∧ b x = y
    exact ⟨fun ⟨h,h'⟩ => ⟨by rwa [h], h⟩, fun ⟨h,h'⟩ => ⟨h',by rwa [← h']⟩⟩
  rw [Function.comp_apply,he,slice_mass]
  rfl

def goodPart (b : Perm X) (G : Set X) := slice b (G ∩ b ⁻¹' G)

omit [Fintype X] [Nonempty X] in
theorem goodPart_sub (b : Perm X) (G : Set X) : goodPart b G ⊆ graph b :=
  fun _ hx => hx.2

theorem loss (b : Perm X) (G : Set X) :
    density (graph b \ goodPart b G) * Fintype.card X ≤ 2 * density Gᶜ := by
  have he : graph b \ goodPart b G = slice b (Gᶜ ∪ b ⁻¹' Gᶜ) := by
    ext ⟨x,y⟩
    simp only [graph,goodPart,slice,Set.mem_diff,Set.mem_setOf_eq,Set.mem_inter_iff,
      Set.mem_union,Set.mem_preimage,Set.mem_compl_iff]
    tauto
  rw [he,slice_mass,two_mul]
  have h := density_union_bound (Set.Subset.rfl (s := Gᶜ ∪ b ⁻¹' Gᶜ))
  simpa only [pull_perm] using h

end LinearTest.Decomp
