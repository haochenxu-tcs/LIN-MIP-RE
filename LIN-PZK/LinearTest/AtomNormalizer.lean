import LinearTest.AtomAction

/-!
# From normalization in the sequence quotient to uniform actions (P G.2)

The approximating diagonal for each sign sequence is unrestricted. The
same generator bounds hold after perturbing the unitaries by vanishing
normalized Hilbert–Schmidt distances.
-/
noncomputable section
namespace LinearTest.Atom

open Filter Finset
open scoped Matrix Topology
attribute [local instance] Matrix.frobeniusNormedAddCommGroup

variable {A : ℕ → Type} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
  {r : ∀ i, A i → ℕ} {l : Filter ℕ}
  {Γ : Type} [Group Γ] [Countable Γ] {S : Set Γ}
  {F : ℕ → Type} [∀ i, Group (F i)]

section Sequences

/-- A finite collection of approximation problems has a worst member, even
when the competing approximants form a noncompact set. The proof uses the
total preorder of attainable upper bounds, with no choice of a minimizer. -/
private theorem worst_test {X Y : Type} [Fintype X] [Nonempty X] (D : X → Y → ℝ) :
    ∃ s : X, ∀ t : X, ∀ y : Y, ∃ z : Y, D t z ≤ D s y := by
  classical
  let R (t s : X) := ∀ y : Y, ∃ z : Y, D t z ≤ D s y
  have h (u : Finset X) : ∃ s, ∀ t ∈ u, R t s := by
    induction u using Finset.induction_on with
    | empty => exact ⟨Classical.arbitrary X, by simp⟩
    | @insert a u _ ih =>
      obtain ⟨s,hs⟩ := ih
      by_cases ha : R a s
      · exact ⟨s, by simpa using And.intro ha hs⟩
      unfold R at ha
      push_neg at ha
      obtain ⟨y,hy⟩ := ha
      refine ⟨a, ?_⟩
      intro t ht z
      rcases mem_insert.mp ht with rfl | htu
      · exact ⟨z,le_rfl⟩
      obtain ⟨w,hw⟩ := hs t htu y
      exact ⟨w,hw.trans (hy z).le⟩
  obtain ⟨s,hs⟩ := h univ
  exact ⟨s, fun t => hs t (mem_univ _)⟩

/-- Coordinate formulation of the inclusion on diagonal sign sequences.
The approximating diagonal can depend on the entire sequence of signs. -/
def NormalizesSigns (l : Filter ℕ) (V : ∀ i, U (r i)) : Prop :=
  ∀ s : ∀ i, A i → Bool, ∃ g : ∀ i, A i → ℂ,
    Tendsto (fun i =>
      ‖(V i).val * diagA (r i) (signs (s i)) * ((V i)⁻¹).val - diagA (r i) (g i)‖ /
        Real.sqrt (Fintype.card (Pt (r i)) : ℝ)) l (𝓝 0)

variable {V W : ∀ i, U (r i)}

/-- Perturbation of a normalizer does not require any bound on the norm
of the approximating diagonal. Only the original sign is conjugated. -/
theorem NormalizesSigns.perturb (h : NormalizesSigns l V)
    (hd : Tendsto (fun i => HS.dist₂ (V i) (W i)) l (𝓝 0)) :
    NormalizesSigns l W := by
  intro s
  obtain ⟨g,hg⟩ := h s
  refine ⟨g, ?_⟩
  have ht := (hd.add hd).add hg
  rw [zero_add, zero_add] at ht
  refine squeeze_zero (fun i => div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) (fun i => ?_) ht
  let T := signU (r i) (s i)
  have hu := HS.invariant.mul (W i * T) (W i)⁻¹ (V i * T) (V i)⁻¹
  rw [HS.invariant.right, HS.invariant.inv, HS.invariant.symm (W i)] at hu
  refine le_trans ?_ (add_le_add hu le_rfl)
  change ‖(W i * T * (W i)⁻¹).val - diagA (r i) (g i)‖ / _ ≤
    ‖(W i * T * (W i)⁻¹).val - (V i * T * (V i)⁻¹).val‖ / _ +
      ‖(V i * T * (V i)⁻¹).val - diagA (r i) (g i)‖ / _
  rw [← add_div]
  exact div_le_div_of_nonneg_right (norm_sub_le_norm_sub_add_norm_sub _ _ _) (Real.sqrt_nonneg _)

variable [∀ i, Nonempty (Pt (r i))]

/-- Sign approximation in the sequence quotient yields a single error
bound in each coordinate which works for all signs simultaneously. -/
theorem NormalizesSigns.uniform (h : NormalizesSigns l V) :
    ∃ e : ℕ → ℝ, Tendsto e l (𝓝 0) ∧ (∀ i, 0 ≤ e i) ∧
      ∀ i, NearSigns (V i) (e i ^ 2 * Fintype.card (Pt (r i))) := by
  let D (i : ℕ) (s : A i → Bool) (g : A i → ℂ) :=
    ‖(V i).val * diagA (r i) (signs s) * ((V i)⁻¹).val - diagA (r i) g‖
  choose s hs using fun i => worst_test (D i)
  obtain ⟨g,hg⟩ := h s
  refine ⟨fun i => D i (s i) (g i) / Real.sqrt (Fintype.card (Pt (r i)) : ℝ),
    hg, fun i => div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  intro i t
  obtain ⟨z,hz⟩ := hs i t (g i)
  have hn : (Fintype.card (Pt (r i)) : ℝ) ≠ 0 := by positivity
  refine ⟨z, ?_⟩
  rw [div_pow, Real.sq_sqrt (by positivity), div_mul_cancel₀ _ hn]
  have he : D i t z = ‖(V i).val * diagA (r i) (signs t) - diagA (r i) z * (V i).val‖ := by
    unfold D
    rw [← HS.right (V i) (_ - diagA (r i) z), sub_mul, Matrix.mul_assoc,
      show ((V i)⁻¹).val * (V i).val = 1 from congrArg Subtype.val (inv_mul_cancel (V i)),
      Matrix.mul_one]
  rw [← he]
  exact pow_le_pow_left₀ (norm_nonneg _) hz 2

omit [Group Γ] [Countable Γ]
theorem normalizer_bounds (Y : Γ → ∀ i, U (r i))
    (hf : ∀ a ∈ S, NormalizesSigns l (Y a))
    (hb : ∀ a ∈ S, NormalizesSigns l (fun i => (Y a i)⁻¹)) :
    ∃ ε : Γ → ℕ → ℝ, (∀ a ∈ S, Tendsto (ε a) l (𝓝 0)) ∧
      (∀ a ∈ S, ∀ i, NearSigns (Y a i) (ε a i ^ 2 * Fintype.card (Pt (r i)))) ∧
      (∀ a ∈ S, ∀ i, NearSigns (Y a i)⁻¹ (ε a i ^ 2 * Fintype.card (Pt (r i)))) := by
  choose! e he he' fe using fun a ha => (hf a ha).uniform
  choose! d hd hd' fd using fun a ha => (hb a ha).uniform
  refine ⟨fun a i => e a i + d a i, fun a ha => ?_, ?_, ?_⟩
  · simpa only [zero_add] using (he a ha).add (hd a ha)
  · intro a ha i s
    obtain ⟨g,hg⟩ := fe a ha i s
    refine ⟨g,hg.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))⟩
    exact pow_le_pow_left₀ (he' a ha i) (le_add_of_nonneg_right (hd' a ha i)) 2
  · intro a ha i s
    obtain ⟨g,hg⟩ := fd a ha i s
    refine ⟨g,hg.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))⟩
    exact pow_le_pow_left₀ (hd' a ha i) (le_add_of_nonneg_left (he' a ha i)) 2

/-- The tests can be performed on the original approximate unitaries
before correcting the representation, provided each generator is close. -/
theorem approx_normalizer_bounds (X Y : Γ → ∀ i, U (r i))
    (hd : ∀ a ∈ S, Tendsto (fun i => HS.dist₂ (X a i) (Y a i)) l (𝓝 0))
    (hf : ∀ a ∈ S, NormalizesSigns l (X a))
    (hb : ∀ a ∈ S, NormalizesSigns l (fun i => (X a i)⁻¹)) :
    ∃ ε : Γ → ℕ → ℝ, (∀ a ∈ S, Tendsto (ε a) l (𝓝 0)) ∧
      (∀ a ∈ S, ∀ i, NearSigns (Y a i) (ε a i ^ 2 * Fintype.card (Pt (r i)))) ∧
      (∀ a ∈ S, ∀ i, NearSigns (Y a i)⁻¹ (ε a i ^ 2 * Fintype.card (Pt (r i)))) := by
  refine normalizer_bounds Y (fun a ha => (hf a ha).perturb (hd a ha)) ?_
  intro a ha
  apply (hb a ha).perturb
  simp only [HS.invariant.inv]
  exact hd a ha

end Sequences

section External

variable [∀ i, Fintype (F i)]

/-- P G.2 for atom-diagonal algebras, allowing testing on approximate
generators. For the exact version take X a i = ρ i (q i a). -/
theorem g2_signs_of_normalizers [∀ i, Nonempty (Pt (r i))]
    (h : RelativeT.Property Γ ⊤) (hS : Subgroup.closure S = ⊤)
    (q : ∀ i, Γ →* F i) (hq : ∀ i, Function.Surjective (q i))
    (ρ : ∀ i, F i →* U (r i)) (X : Γ → ∀ i, U (r i))
    (hd : ∀ a ∈ S, Tendsto (fun i => HS.dist₂ (X a i) (ρ i (q i a))) l (𝓝 0))
    (hf : ∀ a ∈ S, NormalizesSigns l (X a))
    (hb : ∀ a ∈ S, NormalizesSigns l (fun i => (X a i)⁻¹)) :
    ∃ d : ℕ → ℝ, Tendsto d l (𝓝 0) ∧
      ∀ i (g : F i) (s : A i → Bool), ∃ t : A i → Bool,
        HS.dist₂ (ρ i g * signU (r i) s * (ρ i g)⁻¹) (signU (r i) t) ≤ d i := by
  obtain ⟨ε,hε,hf',hb'⟩ := approx_normalizer_bounds X (fun a i => ρ i (q i a)) hd hf hb
  exact g2_signs h hS q hq ρ ε hε hf' hb'

/-- P G.2, uniform commutation with any fixed internal unitary sequence.
The commutation tests and the representation may again differ by a
vanishing normalized error at each generator. -/
theorem g2_commuting (h : RelativeT.Property Γ ⊤) (hS : Subgroup.closure S = ⊤)
    (q : ∀ i, Γ →* F i) (hq : ∀ i, Function.Surjective (q i))
    (ρ : ∀ i, F i →* U (r i)) (X : Γ → ∀ i, U (r i)) (K : ∀ i, U (r i))
    (hd : ∀ a ∈ S, Tendsto (fun i => HS.dist₂ (X a i) (ρ i (q i a))) l (𝓝 0))
    (hk : ∀ a ∈ S, Tendsto (fun i => HS.dist₂ (X a i * K i) (K i * X a i)) l (𝓝 0)) :
    ∃ d : ℕ → ℝ, Tendsto d l (𝓝 0) ∧
      ∀ i (g : F i), HS.dist₂ (ρ i g * K i) (K i * ρ i g) ≤ d i := by
  let D (i : ℕ) (g : F i) := HS.dist₂ (ρ i g * K i) (K i * ρ i g)
  have hD (i : ℕ) (g : F i) :
      D i g = (Real.sqrt (Fintype.card (Pt (r i)) : ℝ))⁻¹ *
        ‖(ρ i g).val * (K i).val - (K i).val * (ρ i g).val‖ := by
    unfold D HS.dist₂
    rw [div_eq_inv_mul]
    rfl
  choose u _ hu using fun i => exists_max_image univ (D i) univ_nonempty
  refine ⟨fun i => D i (u i), ?_, fun i g => hu i g (mem_univ _)⟩
  simp only [hD]
  refine Adjoint.quotient_uniform_filter h hS q hq ρ (fun i => (K i).val)
    (fun i => (Real.sqrt (Fintype.card (Pt (r i)) : ℝ))⁻¹) ?_ u
  intro a ha
  simp only [← hD]
  have ht := (hd a ha).add ((hk a ha).add (hd a ha))
  rw [zero_add, zero_add] at ht
  refine squeeze_zero (fun i => HS.invariant.nonneg _ _) (fun i => ?_) ht
  refine (HS.invariant.triangle _ (X a i * K i) _).trans ?_
  rw [HS.invariant.right, HS.invariant.symm (ρ i (q i a))]
  apply add_le_add le_rfl
  simpa only [HS.invariant.left] using
    HS.invariant.triangle (X a i * K i) (K i * X a i) (K i * ρ i (q i a))


/-- A uniform permutation action from the sequence normalization tests
on unitaries approximating the represented generators. -/
theorem g2_action_of_normalizers [∀ i, Nonempty (Pt (r i))]
    (h : RelativeT.Property Γ ⊤) (hS : Subgroup.closure S = ⊤)
    (q : ∀ i, Γ →* F i) (hq : ∀ i, Function.Surjective (q i))
    (ρ : ∀ i, F i →* U (r i)) (X : Γ → ∀ i, U (r i))
    (hd : ∀ a ∈ S, Tendsto (fun i => HS.dist₂ (X a i) (ρ i (q i a))) l (𝓝 0))
    (hf : ∀ a ∈ S, NormalizesSigns l (X a))
    (hb : ∀ a ∈ S, NormalizesSigns l (fun i => (X a i)⁻¹)) :
    ∃ (T : ∀ i, F i → Equiv.Perm (Pt (r i))) (d : ℕ → ℝ), Tendsto d l (𝓝 0) ∧
      (∀ i g, Carries (ρ i g) (T i g) (d i) ∧ Carries (ρ i g)⁻¹ (T i g)⁻¹ (d i)) ∧
      (∀ i g k, disagreement (T i g * T i k) (T i (g*k)) ≤ 45*(d i)^2) := by
  obtain ⟨ε,hε,hf',hb'⟩ := approx_normalizer_bounds X (fun a i => ρ i (q i a)) hd hf hb
  exact quotient_action h hS q hq ρ ε hε hf' hb'

end External
end LinearTest.Atom
