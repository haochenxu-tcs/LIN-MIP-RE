import LinearTest.RepairFrame

/-!
# The code constructed from mixed-star coordinates

The carrier at a vertex includes every triangle word restricting to
a mixed star word there. The resulting global code is independent
of any tested input word. Pullback along a map respecting the row
and line actions preserves this code.
-/
noncomputable section
namespace LinearTest.Repair.Flags
open Finset Star
open scoped BigOperators Classical

variable {F V E T : Type} [Fintype F] {G : Flags F V E T} {p : ℕ} [Fact p.Prime]
namespace Site
variable {v : V} {U : Type} [AddCommGroup U] [Module (ZMod p) U] [Fintype U]
variable (S : G.Site v p U)

def planar : Submodule (ZMod p) (T → ZMod p) where
  carrier := {a | ∃ Q, Row Q ∧ Line Q ∧ ∀ i ∈ G.star v, Q (S.θ i) = a (G.tri i)}
  zero_mem' := ⟨0,by intro a b w;simp,by intro a b w;simp,fun _ _ => rfl⟩
  add_mem' := by
    rintro a b ⟨X,hX,hX',h⟩ ⟨Y,hY,hY',h'⟩
    refine ⟨X+Y,?_,?_,?_⟩
    · intro c d w
      simp only [Pi.add_apply]
      linear_combination hX c d w + hY c d w
    · intro c d w
      simp only [Pi.add_apply]
      linear_combination hX' c d w + hY' c d w
    · intro i hi
      simp only [Pi.add_apply,h _ hi,h' _ hi]
  smul_mem' := by
    rintro r a ⟨X,hX,hX',h⟩
    refine ⟨r • X,?_,?_,?_⟩
    · intro c d w
      simp only [Pi.smul_apply,smul_eq_mul]
      linear_combination r * hX c d w
    · intro c d w
      simp only [Pi.smul_apply,smul_eq_mul]
      linear_combination r * hX' c d w
    · intro i hi
      simp only [Pi.smul_apply,h _ hi]

end Site

variable {U : V → Type} [∀ v, AddCommGroup (U v)] [∀ v, Module (ZMod p) (U v)]
  [∀ v, Fintype (U v)] (S : ∀ v, G.Site v p (U v))

def locals (v : V) := (S v).planar
def mixedCode := G.code (locals S)

theorem atlas_of_counts {R : E → Frame p T} {η : ℝ}
    (he : η < 1/2) (hr : ∀ i, R (G.edge (G.swap i)) = R (G.edge i))
    (hfit : ∀ v, (S v).Fits R)
    (hs : ∀ v, Site.Retention (G:=G) (v:=v) (p:=p) (U:=U v) η) :
    G.Atlas (locals S) (G.panels R) η := by
  refine ⟨G.panels_reverse R hr,?_⟩
  intro v
  exact ⟨U v,inferInstance,inferInstance,inferInstance,(S v).chart,
    (S v).dense (hs v),(S v).large he (hs v),fun _ => Iff.rfl,
    (S v).panel_model (hfit v),(S v).keeps_row (hs v),(S v).keeps_line (hs v)⟩

def Respects (σ : V → V) (π : T → T) : Prop :=
  ∀ v, ∃ (τ : W (U v) p → W (U (σ v)) p) (α : U v → U (σ v)) (β : ZMod p → ZMod p),
    (∀ a w, τ (row a w) = row (α a) (τ w)) ∧
    (∀ b w, τ (line b w) = line (β b) (τ w)) ∧
    ∀ i ∈ G.star v, ∃ j ∈ G.star (σ v), G.tri j = π (G.tri i) ∧
      (S (σ v)).θ j = τ ((S v).θ i)

omit [∀ v, Fintype (U v)] in
theorem invariant {σ : V → V} {π : T → T} (h : Respects S σ π)
    {f : T → ZMod p} (hf : f ∈ mixedCode S) : f ∘ π ∈ mixedCode S := by
  refine G.pullback_mem σ π ?_ ?_ hf
  · intro i
    obtain ⟨τ,α,β,_,_,hi⟩ := h (G.base i)
    obtain ⟨j,hj,he,_⟩ := hi i (G.mem_star.mpr rfl)
    exact ⟨j,G.mem_star.mp hj,he⟩
  · intro v a ha
    obtain ⟨τ,α,β,h₁,h₂,hi⟩ := h v
    obtain ⟨Q,hr,hl,hq⟩ := ha
    refine ⟨Q ∘ τ,?_,?_,?_⟩
    · intro b c w
      simp only [Function.comp_apply,h₁]
      exact hr _ _ _
    · intro b c w
      simp only [Function.comp_apply,h₂]
      exact hl _ _ _
    · intro i hi'
      obtain ⟨j,hj,he,he'⟩ := hi i hi'
      simpa only [Function.comp_apply,he,he'] using hq _ hj

end LinearTest.Repair.Flags
