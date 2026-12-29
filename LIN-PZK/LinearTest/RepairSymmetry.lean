import LinearTest.RepairDiscard

/-! # The component cutoff and the product code respect commuting maps

The map may permute whole components. The coordinate laws express
intertwining of the panel translations. They do not mention codewords.
-/
noncomputable section
namespace LinearTest.Repair
open Finset Star Flags Selection
open scoped BigOperators Classical

variable {p M : ℕ} [Fact p.Prime] {δ η : ℝ} {I : Type}
variable (C : I → Component p M δ η)

structure Symmetry where
  σ : Equiv.Perm I
  π : ∀ i, (C i).T ≃ (C (σ i)).T
  φ : ∀ i, (C i).F ≃ (C (σ i)).F
  ρ : ∀ i, (C i).V → (C (σ i)).V
  base : ∀ i j, (C (σ i)).G.base (φ i j) = ρ i ((C i).G.base j)
  tri : ∀ i j, (C (σ i)).G.tri (φ i j) = π i ((C i).G.tri j)
  chart : ∀ i v, ∃ (τ : W ((C i).U v) p → W ((C (σ i)).U (ρ i v)) p)
      (α : (C i).U v → (C (σ i)).U (ρ i v)) (β : ZMod p → ZMod p),
    (∀ a w, τ (row a w) = row (α a) (τ w)) ∧
    (∀ b w, τ (line b w) = line (β b) (τ w)) ∧
    ∀ j ∈ (C i).G.star v, ((C (σ i)).S (ρ i v)).θ (φ i j) = τ (((C i).S v).θ j)

namespace Symmetry
variable {C} (H : Symmetry C)

theorem pullback (i : I) {f : (C (H.σ i)).T → ZMod p} (hf : f ∈ (C (H.σ i)).space) :
    f ∘ H.π i ∈ (C i).space := by
  obtain ⟨z,hz,he⟩ := hf
  refine ⟨fun v => z (H.ρ i v) ∘ H.π i,?_,?_⟩
  · intro v
    obtain ⟨τ,α,β,h₁,h₂,hj⟩ := H.chart i v
    obtain ⟨Q,hr,hl,hq⟩ := hz (H.ρ i v)
    refine ⟨Q ∘ τ,?_,?_,?_⟩
    · intro b c w
      simp only [Function.comp_apply,h₁]
      exact hr _ _ _
    · intro b c w
      simp only [Function.comp_apply,h₂]
      exact hl _ _ _
    · intro j hj'
      have hm : H.φ i j ∈ (C (H.σ i)).G.star (H.ρ i v) := by
        rw [mem_star,H.base,(C i).G.mem_star.mp hj']
      simpa only [Function.comp_apply,hj j hj',H.tri] using hq _ hm
  · intro j
    simpa only [Function.comp_apply,H.base,H.tri] using he (H.φ i j)

variable (A : Source p) (q : ℝ)

theorem fraction_eq (i : I) : fraction A C (H.σ i) = fraction A C i := by
  unfold fraction
  rw [Fintype.card_congr (H.φ i)]

def index (i : Big A C q) : Big A C q :=
  ⟨H.σ i.val,by rw [H.fraction_eq];exact i.property⟩

def action (g : ∀ i, (big C A q i).T → ZMod p) :
    ∀ i, (big C A q i).T → ZMod p :=
  fun i => g (H.index A q i) ∘ H.π i.val

theorem invariant {g : ∀ i, (big C A q i).T → ZMod p}
    (h : g ∈ Component.unionCode (big C A q)) :
    H.action A q g ∈ Component.unionCode (big C A q) :=
  fun i => H.pullback i.val (h (H.index A q i))

theorem range_invariant (S : Selection A C) (u : A.F → A.F)
    (hu : ∀ i j, u (S.flag ⟨i,j⟩) = S.flag ⟨H.σ i,H.φ i j⟩)
    (j : A.F) (hj : j ∈ Set.range (S.keep q).flag) : u j ∈ Set.range (S.keep q).flag := by
  obtain ⟨⟨i,x⟩,rfl⟩ := hj
  exact ⟨⟨H.index A q i,H.φ i.val x⟩,(hu i.val x).symm⟩

end Symmetry
end LinearTest.Repair
