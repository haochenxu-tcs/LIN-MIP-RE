import LinearTest.AdjointFilter
import LinearTest.AtomRound
import LinearTest.AtomTensor

/-!
# Uniform matching for exact external representations (P G.2)

The atom ranks, dimensions, quotient groups and labels may all vary.
The filter includes the case of an ultrafilter.  Errors on generators
use the Frobenius norm and the original dimension, even in the tensor
representation.
-/
noncomputable section
namespace LinearTest.Atom

open Filter Finset
open scoped Matrix Topology
attribute [local instance] Matrix.frobeniusNormedAddCommGroup

section Bounds

variable {A : Type} [Fintype A] [DecidableEq A] {r : A → ℕ}

/-- Tensor displacement divided by the norm of the tensor test. -/
def tensorMove (V : U r) : ℝ :=
  (Real.sqrt (Fintype.card (Pt r) : ℝ))⁻¹ *
    ‖(tensor V).val * omega r - omega r * (tensor V).val‖

theorem tensorMove_nonneg (V : U r) : 0 ≤ tensorMove V := by
  unfold tensorMove
  positivity

theorem tensorMove_sq (V : U r) :
    tensorMove V ^ 2 =
      2 * ((Fintype.card (Pt r) : ℝ) - overlap r (weights V)) / Fintype.card (Pt r) := by
  rw [tensorMove, mul_pow, inv_pow, Real.sq_sqrt (by positivity), tensor_gap, div_eq_mul_inv,
    mul_comm]

theorem NearSigns.tensorMove_le {V : U r} {ε : ℝ}
    (hf : NearSigns V (ε ^ 2 * Fintype.card (Pt r)))
    (hb : NearSigns V⁻¹ (ε ^ 2 * Fintype.card (Pt r))) :
    tensorMove V ≤ 6 * ‖ε‖ := by
  have hb' := hb.cost
  rw [weights_inv] at hb'
  have hd := deficit_le (coupling V) hf.cost hb'
  apply le_of_sq_le_sq _ (by positivity)
  rw [tensorMove_sq, mul_pow, Real.norm_eq_abs, sq_abs]
  by_cases hn : (Fintype.card (Pt r) : ℝ) = 0
  · rw [hn, div_zero]
    positivity
  apply (div_le_iff₀ (lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hn))).mpr
  linarith only [hd, mul_nonneg (sq_nonneg ε) (Nat.cast_nonneg (α := ℝ) (Fintype.card (Pt r)))]

theorem loss_le_tensorMove (V : U r) :
    lost r (weights V) / Fintype.card (Pt r) ≤ 2 * tensorMove V ^ 2 := by
  rw [tensorMove_sq, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  linarith only [lost_of_overlap (coupling V)]

theorem lost_weights_nonneg (V : U r) : 0 ≤ lost r (weights V) := by
  apply sum_nonneg
  intro b _
  apply sum_nonneg
  intro a _
  split
  · exact le_rfl
  · exact (coupling V).nn b a

end Bounds

variable {A : ℕ → Type} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
  {r : ∀ i, A i → ℕ} {l : Filter ℕ}
  {Γ : Type} [Group Γ] [Countable Γ] {S : Set Γ}

/-- Generator tests control the tensor displacement for arbitrary varying labels. -/
theorem tensorMove_uniform (h : RelativeT.Property Γ ⊤) (hS : Subgroup.closure S = ⊤)
    (ρ : ∀ i, Γ →* U (r i)) (ε : Γ → ℕ → ℝ)
    (hε : ∀ a ∈ S, Tendsto (ε a) l (𝓝 0))
    (hf : ∀ a ∈ S, ∀ i, NearSigns (ρ i a) (ε a i ^ 2 * Fintype.card (Pt (r i))))
    (hb : ∀ a ∈ S, ∀ i, NearSigns (ρ i a)⁻¹ (ε a i ^ 2 * Fintype.card (Pt (r i))))
    (g : ℕ → Γ) :
    Tendsto (fun i => tensorMove (ρ i (g i))) l (𝓝 0) := by
  refine Adjoint.adjoint_uniform_filter h hS (fun i => tensor.comp (ρ i))
    (fun i => omega (r i)) (fun i => (Real.sqrt (Fintype.card (Pt (r i)) : ℝ))⁻¹) ?_ g
  intro a ha
  refine squeeze_zero (fun i => tensorMove_nonneg (ρ i a))
    (fun i => (hf a ha i).tensorMove_le (hb a ha i)) ?_
  simpa only [norm_zero, mul_zero] using (hε a ha).norm.const_mul 6

/-- The unmatched mass fraction tends to zero along all varying group labels. -/
theorem g2_uniform (h : RelativeT.Property Γ ⊤) (hS : Subgroup.closure S = ⊤)
    (ρ : ∀ i, Γ →* U (r i)) (ε : Γ → ℕ → ℝ)
    (hε : ∀ a ∈ S, Tendsto (ε a) l (𝓝 0))
    (hf : ∀ a ∈ S, ∀ i, NearSigns (ρ i a) (ε a i ^ 2 * Fintype.card (Pt (r i))))
    (hb : ∀ a ∈ S, ∀ i, NearSigns (ρ i a)⁻¹ (ε a i ^ 2 * Fintype.card (Pt (r i))))
    (g : ℕ → Γ) :
    Tendsto (fun i => lost (r i) (weights (ρ i (g i))) / Fintype.card (Pt (r i))) l (𝓝 0) := by
  have ht := tensorMove_uniform h hS ρ ε hε hf hb g
  refine squeeze_zero (fun i => div_nonneg (lost_weights_nonneg _) (Nat.cast_nonneg _))
    (fun i => loss_le_tensorMove (ρ i (g i))) ?_
  simpa only [zero_pow (by decide : 2 ≠ 0), mul_zero] using (ht.pow 2).const_mul 2

variable {F : ℕ → Type} [∀ i, Group (F i)]

/-- In particular this holds for every sequence of labels in finite quotients. -/
theorem g2_quotient (h : RelativeT.Property Γ ⊤) (hS : Subgroup.closure S = ⊤)
    (q : ∀ i, Γ →* F i) (hq : ∀ i, Function.Surjective (q i))
    (ρ : ∀ i, F i →* U (r i)) (ε : Γ → ℕ → ℝ)
    (hε : ∀ a ∈ S, Tendsto (ε a) l (𝓝 0))
    (hf : ∀ a ∈ S, ∀ i, NearSigns (ρ i (q i a)) (ε a i ^ 2 * Fintype.card (Pt (r i))))
    (hb : ∀ a ∈ S, ∀ i, NearSigns (ρ i (q i a))⁻¹ (ε a i ^ 2 * Fintype.card (Pt (r i))))
    (g : ∀ i, F i) :
    Tendsto (fun i => lost (r i) (weights (ρ i (g i))) / Fintype.card (Pt (r i))) l (𝓝 0) := by
  choose u hu using fun i => hq i (g i)
  have ht := g2_uniform h hS (fun i => (ρ i).comp (q i)) ε hε hf hb u
  simpa only [MonoidHom.comp_apply, hu] using ht

theorem signU_cost {B : Type} [Fintype B] [DecidableEq B]
    {d : B → ℕ} (V : U d) (s t : B → Bool) :
    HS.dist₂ (V * signU d s * V⁻¹) (signU d t) ^ 2 =
      Cost (weights V) (signs s) (signs t) / Fintype.card (Pt d) := by
  rw [HS.dist₂, div_pow, Real.sq_sqrt (by positivity), cost_eq]
  change ‖V.val * diagA d (signs s) * (V⁻¹).val - diagA d (signs t)‖ ^ 2 / _ = _
  rw [← HS.right V (_ - diagA d (signs t)), sub_mul, Matrix.mul_assoc,
    show (V⁻¹).val * V.val = 1 from congrArg Subtype.val (inv_mul_cancel V), Matrix.mul_one]

/-- One vanishing error controls every element and every sign, including
choices that depend on the coordinate. -/
theorem g2_signs [∀ i, Fintype (F i)] (h : RelativeT.Property Γ ⊤)
    (hS : Subgroup.closure S = ⊤)
    (q : ∀ i, Γ →* F i) (hq : ∀ i, Function.Surjective (q i))
    (ρ : ∀ i, F i →* U (r i)) (ε : Γ → ℕ → ℝ)
    (hε : ∀ a ∈ S, Tendsto (ε a) l (𝓝 0))
    (hf : ∀ a ∈ S, ∀ i, NearSigns (ρ i (q i a)) (ε a i ^ 2 * Fintype.card (Pt (r i))))
    (hb : ∀ a ∈ S, ∀ i, NearSigns (ρ i (q i a))⁻¹ (ε a i ^ 2 * Fintype.card (Pt (r i)))) :
    ∃ d : ℕ → ℝ, Tendsto d l (𝓝 0) ∧
      ∀ i (g : F i) (s : A i → Bool), ∃ t : A i → Bool,
        HS.dist₂ (ρ i g * signU (r i) s * (ρ i g)⁻¹) (signU (r i) t) ≤ d i := by
  let L (i : ℕ) (g : F i) := lost (r i) (weights (ρ i g))
  choose u _ hu using fun i => exists_max_image univ (L i) univ_nonempty
  have ht := g2_quotient h hS q hq ρ ε hε hf hb u
  refine ⟨fun i => Real.sqrt (4 * (L i (u i) / Fintype.card (Pt (r i)))), ?_, ?_⟩
  · simpa only [mul_zero, Real.sqrt_zero] using (ht.const_mul 4).sqrt
  intro i g s
  obtain ⟨t,ht⟩ := sign_transfer (coupling (ρ i g)) s
  refine ⟨t, Real.le_sqrt_of_sq_le ?_⟩
  rw [signU_cost, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right (ht.trans ?_) (Nat.cast_nonneg _)
  exact mul_le_mul_of_nonneg_left (hu i g (mem_univ _)) (by norm_num)

end LinearTest.Atom
