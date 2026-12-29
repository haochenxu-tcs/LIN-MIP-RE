import LinearTest.RelativeT

/-!
# Separable reduction for P K.4 and E E.4

The orbit of an almost invariant sequence under a countable group is
countable. Its closed complex span is an invariant separable Hilbert space.
This allows direct-integral arguments for separable representations without
imposing a separability condition on the statement of relative property (T).
-/

noncomputable section
namespace LinearTest.RelativeT
open Filter TopologicalSpace
open scoped Topology

def SeparableTests (Γ : Type) [Group Γ] (N : Subgroup Γ) : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [SeparableSpace E] (π : Γ →* (E ≃ₗᵢ[ℂ] E)) (x : ℕ → E), (∀ n, ‖x n‖ = 1) →
    (∀ g, Tendsto (fun n => ‖π g (x n) - x n‖) atTop (𝓝 0)) →
    ∃ v : E, v ≠ 0 ∧ ∀ g ∈ N, π g v = v

variable {Γ : Type} [Group Γ] [Countable Γ]

/-- A common closed separable invariant subspace containing all chosen vectors. -/
theorem orbit_span {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (π : Γ →* (E ≃ₗᵢ[ℂ] E)) (x : ℕ → E) :
    ∃ W : Submodule ℂ E, IsClosed (W : Set E) ∧ SeparableSpace W ∧
      (∀ n, x n ∈ W) ∧ ∀ g : Γ, ∀ y ∈ W, π g y ∈ W := by
  let a : Γ × ℕ → E := fun p => π p.1 (x p.2)
  let U := Submodule.span ℂ (Set.range a)
  let W := U.topologicalClosure
  have hs : IsSeparable (U : Set E) := (Set.countable_range a).isSeparable.span
  have hc : IsSeparable (W : Set E) := hs.closure
  have hmem (g : Γ) (n : ℕ) : π g (x n) ∈ W :=
    U.le_topologicalClosure (Submodule.subset_span (Set.mem_range_self (f := a) (g,n)))
  refine ⟨W, U.isClosed_topologicalClosure, hc.separableSpace, ?_, ?_⟩
  · intro n
    have h := hmem 1 n
    rw [map_one] at h
    exact h
  · intro g
    let L : E →ₗ[ℂ] E := (π g).toLinearEquiv.toLinearMap
    have h : W ≤ W.comap L := by
      apply U.topologicalClosure_minimal
      · refine Submodule.span_le.mpr ?_
        rintro _ ⟨⟨b,n⟩, rfl⟩
        change π g (π b (x n)) ∈ W
        rw [← act_mul]
        exact hmem _ _
      · exact U.isClosed_topologicalClosure.preimage (π g).continuous
    exact fun _ hy => h hy

theorem of_separable {N : Subgroup Γ} (h : SeparableTests Γ N) : Property Γ N := by
  intro E _ _ _ π x hx ha
  obtain ⟨W, hc, hs, hm, hw⟩ := orbit_span π x
  letI : CompleteSpace W := hc.completeSpace_coe
  letI : SeparableSpace W := hs
  let y : ℕ → W := fun n => ⟨x n, hm n⟩
  obtain ⟨v, hv, hN⟩ := h W (restrictAction π W hw) y (fun n => hx n) (fun g => ha g)
  exact ⟨v, fun h0 => hv (Subtype.ext h0), fun g hg => congrArg Subtype.val (hN g hg)⟩

theorem property_iff_separable (N : Subgroup Γ) : Property Γ N ↔ SeparableTests Γ N := by
  refine ⟨?_, of_separable⟩
  intro h E _ _ _ _ π x hx ha
  exact h E π x hx ha

end LinearTest.RelativeT
