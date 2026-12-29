import Advance.MaskFits
/-! Transport all masks through arbitrary group isomorphisms. -/
noncomputable section
namespace LinearTest.BitGame
open Character Equiv ExpanderMass Finset Filter
open scoped BigOperators Classical Topology
set_option maxHeartbeats 400000
variable {X Y B Ω : Type} [Fintype X] [Fintype Y] [CommGroup B] {p : ℕ} [Fact p.Prime]
    {ε δ : ℝ}

variable [Nonempty X] [Nonempty Y] {G H : Type} [Group G] [Group H]
    {P Q : Patch Ω B p} {j : Fin P.size → X} {i : Fin Q.size → Y}
    {e : X ↪ Ω} {f : Y ↪ Ω} {U : Perm Ω} {F : Ω → ZMod p}
    (V : G → Perm X) (W : H → Perm Y) (a : G ≃* B) (b : H ≃* B)
    (u : MulAut B) (θ : G → H)

theorem paired_frames (he : ∀ x, u (a x) = b (θ x))
    (hP : Models (Framing.turn P u) j (F ∘ e) (fun x => V (a.symm (u.symm x))) δ ε)
    (hQ : Models Q i (F ∘ f) (fun x => W (b.symm x)) δ ε)
    {t : ℝ} {k : ℕ} (hf : Path.Fits e f U F V (W ∘ θ) t)
    (hg : Path.Fits f e U⁻¹ F (W ∘ θ) V t) (hd : maskCost k ε t < δ) :
    sig k (Framing.turn P u) = sig k Q := by
  let c := a.symm ∘ u.symm
  have hw : (fun x => W (b.symm x)) = (W ∘ θ) ∘ c := by
    funext x
    apply congrArg W
    apply b.injective
    simp only [MulEquiv.apply_symm_apply,← he,c,Function.comp_apply]
  rw [hw] at hQ
  exact Models.same hP hQ (hf.precomp c) (hg.precomp c) hd

end LinearTest.BitGame
