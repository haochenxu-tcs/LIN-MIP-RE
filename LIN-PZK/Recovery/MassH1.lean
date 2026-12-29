import Recovery.MassHigh

/-!
# Uniform H1 without a measured model
-/
noncomputable section
namespace LinearTest.Pruning.Corners
open Finset Repair Filter Star
open scoped BigOperators Classical Topology

variable {F V E : ℕ → Type} [∀ n, Fintype (F n)] [∀ n, Fintype (V n)]
    (G : ∀ n, Corners (F n) (V n) (E n)) {q p : ℕ} [Fact p.Prime]

theorem uniform_h1_finite {γ : ℝ}
    (hg : 0 < γ) (hg' : γ < 1/2) (hp : 1/(p:ℝ) ≤ γ^2)
    (hmask : Tendsto (fun n => (G n).error) atTop (𝓝 0))
    (hm : CutFloor G q)
    (hc : ∀ n x, ∃ (U : Type) (_ : AddCommGroup U) (_ : Module (ZMod p) U) (_ : Fintype U),
      Nonempty ((G n).Original x p U)) :
    ∃ ε : ℕ → ℝ, (∀ n, 0 ≤ ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ n, (G n).ApproxH1 q (γ/(1-γ)) (ε n) := by
  choose f hf hn hw using fun n => (G n).extremizer q (γ/(1-γ))
  refine ⟨_,hn,?_,hw⟩
  refine tendsto_order.mpr ⟨fun b hb => Eventually.of_forall fun n => hb.trans_le (hn n),?_⟩
  intro b hb
  let a := b/16
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨η,hη,hc'⟩ := hm (a^3/2) (by positivity)
  obtain ⟨N,hN⟩ := exists_nat_gt (1/η)
  have hN' : 0 < N := Nat.cast_pos.mp ((by positivity : (0:ℝ) < 1/η).trans hN)
  have hx : 1 < (N:ℝ)*η := (div_lt_iff₀ hη).mp hN
  have ht := ((hmask.const_mul (72:ℝ)).const_mul ((N:ℝ)/(a/N)^2)).const_add 1
  simp only [mul_zero,add_zero] at ht
  filter_upwards [hc',ht.eventually (gt_mem_nhds hx)] with n hcut hsmall
  by_contra! h
  have hv : 8*a < (G n).defect q (γ/(1-γ)) (f n) :=
    lt_of_lt_of_le (by unfold a;linarith only [hb]) h
  exact not_lt_of_ge (le_of_lt hsmall)
    ((G n).violation_energy hg hg' hp (hc n) (hf n) (hw n) ha hcut hv hN')

end LinearTest.Pruning.Corners
