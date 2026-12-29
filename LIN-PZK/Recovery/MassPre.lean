import Recovery.MassWalk
import LinearTest.RepairOriginal

/-!
# A finite pre-gap estimate from the original mixed stars

The algebraic identity relating a two-step sample to a one-step sample
may fail at erased flags. A function taking values in [0,3] incurs
at most nine units of loss per such flag.
-/
noncomputable section
namespace LinearTest.Pruning.Corners
open Finset Star Repair
open scoped BigOperators Classical

variable {F V E : Type} [Fintype F] {G : Corners F V E}
    {x : V} {p : ℕ} [Fact p.Prime] {U : Type}
    [AddCommGroup U] [Module (ZMod p) U] [Fintype U] {γ : ℝ}

theorem Original.directional (C : G.Original x p U) (hg : 0 < γ)
    (hp : 1/(p:ℝ) ≤ γ^2) (f : V → ℝ) :
    G.avg x (fun i => f (G.head i) * f (G.head (G.flip i))) ≤
      γ * G.avg x (fun i => (f (G.head i))^2) +
      (1-γ) * (G.walk f x)^2 := by
  have hx : Star.OnRows (C.read (f ∘ G.head) true) :=
    fun a w => congrArg f (G.edge_head (C.rows a w))
  have hy : Star.OnLines (C.read (f ∘ G.head) false) :=
    fun b w => congrArg f (G.edge_head (C.lines b w))
  have hu := Star.upper hg hp hx hy
  simp only [walk,C.average,Original.read,C.flip,Bool.not_true,Bool.not_false,
    Function.comp_apply] at hu ⊢
  have hs (w : Star.W U p) : f (G.head (C.index (false,w))) * f (G.head (C.index (true,w))) =
      f (G.head (C.index (true,w))) * f (G.head (C.index (false,w))) := mul_comm _ _
  simp only [hs]
  linarith only [hu]

variable (G) [Fintype V]

theorem directions (hg : 0 < γ) (hp : 1/(p:ℝ) ≤ γ^2)
    (hc : ∀ x, ∃ (U : Type) (_ : AddCommGroup U) (_ : Module (ZMod p) U) (_ : Fintype U),
      Nonempty (G.Original x p U))
    (f : V → ℝ) :
    (𝔼 i, f (G.head i) * f (G.head (G.flip i))) ≤
      γ * G.second f + (1-γ) * G.second (G.walk f) := by
  have hh (x : V) : G.avg x (fun i => f (G.head i) * f (G.head (G.flip i))) ≤
      γ * G.avg x (fun i => (f (G.head i))^2) + (1-γ) * (G.walk f x)^2 := by
    obtain ⟨U,a,b,c,⟨C⟩⟩ := hc x
    exact C.directional hg hp f
  have h := expect_le_expect (s := univ) (fun i _ => hh (G.base i))
  have h₁ := G.head_mean (fun x => f x ^ 2)
  simp only [avg,star,expect_add_distrib,← mul_expect,condition] at h
  rw [h₁] at h
  exact h

omit [Fintype V] in
theorem triangle_charge {f : V → ℝ} (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 3) :
    G.pair f f ≤ (𝔼 i, f (G.head i) * f (G.head (G.flip i))) + 9*G.error := by
  have hstep (i : F) :
      f (G.base (G.flip (G.swap i))) * f (G.head (G.flip (G.swap i))) ≤
      f (G.head i) * f (G.head (G.flip i)) + 9 * ind (G.erased i) := by
    rw [G.base_flip]
    by_cases h : G.erased i
    · have hc := mul_le_mul (hf (G.base (G.swap i))).2 (hf (G.head (G.flip (G.swap i)))).2
        (hf _).1 (by norm_num : (0:ℝ) ≤ 3)
      rw [ind,if_pos h]
      linarith only [hc,mul_nonneg (hf (G.head i)).1 (hf (G.head (G.flip i))).1]
    · simp only [head,G.third i h,ind,if_neg h,mul_zero,add_zero,le_refl]
  have h := expect_le_expect (s := univ) (fun i _ => hstep i)
  have flip (g : F → ℝ) : (𝔼 i, g (G.flip i)) = 𝔼 i, g i :=
    Fintype.expect_equiv G.flip _ _ (fun _ => rfl)
  rw [G.swap_avg (fun i => f (G.base (G.flip i)) * f (G.head (G.flip i))),
      flip (fun i => f (G.base i)*f (G.head i)),expect_add_distrib,← mul_expect] at h
  exact h

/-- The lower bound obtained by the link inequality, stated for every
bounded test on the vertices. -/
theorem original_pre (hg : 0 < γ) (hg' : γ < 1/2) (hp : 1/(p:ℝ) ≤ γ^2)
    (hc : ∀ x, ∃ (U : Type) (_ : AddCommGroup U) (_ : Module (ZMod p) U) (_ : Fintype U),
      Nonempty (G.Original x p U))
    {f : V → ℝ} (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 3) :
    -(18*G.error) ≤ G.quad (γ/(1-γ)) f := by
  have hu := (G.triangle_charge hf).trans (add_le_add (G.directions hg hp hc f) le_rfl)
  have he : 0 ≤ G.error := expect_nonneg fun _ _ => (ind_mem _).1
  have h₀ : 0 < 1-γ := by linarith
  apply le_of_mul_le_mul_left _ h₀
  rw [G.quad_formula]
  have h₁ : (1-γ)*(γ/(1-γ)) = γ := mul_div_cancel₀ _ h₀.ne'
  linarith only [hu,congrArg (· * G.pair f f) h₁, congrArg (· * G.second f) h₁,
    mul_nonneg (show 0 ≤ 1/2-γ by linarith) he]

end LinearTest.Pruning.Corners
