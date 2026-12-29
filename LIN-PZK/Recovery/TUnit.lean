import Recovery.TGame
import Recovery.TSL3
import LinearTest.SmoothIntegral

/-! # Restricting an elementary action to integral shear matrices -/
noncomputable section
namespace LinearTest.Kazhdan.Upgrade
open RelativeT Draw Tag Filter
open scoped Topology

variable {R E : Type} [Ring R] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (π : EL₃ R →* E ≃ₗᵢ[ℂ] E)

def transfer (R : Type) [Ring R] : EL₃ ℤ →* EL₃ R :=
  let f : (M ℤ)ˣ →* (M R)ˣ := Units.map (Int.castRingHom R).mapMatrix.toMonoidHom
  (f.comp (EL ℤ (Fin 3)).subtype).codRestrict (EL R (Fin 3))
    (fun g => map_EL (Int.castRingHom R) g.property)

def fromSL (R : Type) [Ring R] : Gamma →* EL₃ R :=
  (transfer R).comp (Levi.identify 3).toMonoidHom

theorem fromSL_shear {i j : Fin 3} (h : i ≠ j) (z : ℤ) :
    fromSL R (Draw.shear h z) = rootAt h (z:R) := by
  apply Subtype.ext
  change Units.map (Int.castRingHom R).mapMatrix.toMonoidHom
    (Levi.emb 3 (Levi.shear h z)) = root h (z:R)
  rw [Levi.emb_shear,map_root]
  rfl

theorem integral (x : ℕ → E)
    (hx : ∀ g, Tendsto (fun n => ‖π g (x n) - x n‖) atTop (𝓝 0)) :
    ∃ y : ℕ → E, (∀ n, ∀ {i j : Fin 3} (h : i ≠ j) (z : ℤ),
      π (rootAt h (z:R)) (y n) = y n) ∧
      Tendsto (fun n => ‖y n - x n‖) atTop (𝓝 0) ∧
      (∀ g, Tendsto (fun n => ‖π g (y n) - y n‖) atTop (𝓝 0)) := by
  obtain ⟨y,hy,hd⟩ := RelativeT.close sl3_property (π.comp (fromSL R)) x
    (fun g => hx (fromSL R g))
  refine ⟨y,?_,hd,fun g => ?_⟩
  · intro n i j h z
    rw [← fromSL_shear]
    exact hy n (Draw.shear h z) (Subgroup.mem_top _)
  · refine squeeze_zero (fun _ => norm_nonneg _) (fun n => δ_shift π g (y n) (x n)) ?_
    simpa only [mul_zero,add_zero,δ] using (hx g).add (hd.const_mul 2)

omit [CompleteSpace E] in
theorem full (x : E) (h₁ : x ∈ F π (M₁ R)) (h₂ : x ∈ F π (M₂ R)) :
    ∀ g : EL₃ R, π g x = x := by
  let H := Subgroup.closure (M₁ R ∪ M₂ R)
  have h : H = ⊤ := all_roots H
    (fun i => Subgroup.subset_closure (.inl (.inl ⟨i,rfl⟩)))
    (fun i => Subgroup.subset_closure (.inl (.inr ⟨i,rfl⟩)))
    (fun i => Subgroup.subset_closure (.inr (.inl ⟨i,rfl⟩)))
    (fun i => Subgroup.subset_closure (.inr (.inr ⟨i,rfl⟩)))
  have hu : x ∈ F π (M₁ R ∪ M₂ R) := by
    rw [F_iff]
    rintro g (hg|hg)
    · exact (F_iff π).mp h₁ g hg
    · exact (F_iff π).mp h₂ g hg
  exact fun g => hu g (show g ∈ H by rw [h];exact Subgroup.mem_top _)

theorem finish (x y : ℕ → E) (h₁ : ∀ n, ‖x n‖ = 1)
    (hd : Tendsto (fun n => ‖y n - x n‖) atTop (𝓝 0))
    (hu : Tendsto (fun n => ‖y n-proj (F π (M₁ R)) (y n)‖) atTop (𝓝 0))
    (hv : Tendsto (fun n => ‖y n-proj (F π (M₂ R)) (y n)‖) atTop (𝓝 0)) :
    ∃ v : E, v ≠ 0 ∧ ∀ g ∈ (⊤ : Subgroup (EL₃ R)), π g v = v := by
  let U := F π (M₁ R)
  let V := F π (M₂ R)
  by_contra! h
  have hI : ∀ z, z ∈ U → z ∈ V → z = (0:E) := by
    intro z hz hz'
    by_contra hn
    obtain ⟨g,_,hg⟩ := h z hn
    exact hg (full π z hz hz' g)
  have hg : ∀ C : ℝ, ∃ z : U, C * ‖z.val-proj V z.val‖ < ‖z.val‖ := by
    intro C
    have hs : Tendsto (fun n => |C| * (‖y n-proj U (y n)‖+‖y n-proj V (y n)‖) +
        (‖y n-proj U (y n)‖+‖y n-x n‖)) atTop (𝓝 0) := by
      simpa only [add_zero,mul_zero] using ((hu.add hv).const_mul |C|).add (hu.add hd)
    obtain ⟨n,hn⟩ := (hs.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))).exists
    let z := proj U (y n)
    refine ⟨⟨z,proj_mem _ _⟩,?_⟩
    have hz : ‖z-proj V z‖ ≤ ‖y n-z‖+‖y n-proj V (y n)‖ := by
      refine (proj_minimal V z (proj_mem V (y n))).trans ?_
      rw [norm_sub_rev (y n) z]
      exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    have hk := mul_le_mul (le_abs_self C) hz (norm_nonneg _) (abs_nonneg _)
    have hx := norm_sub_norm_le (x n) (y n)
    rw [h₁,norm_sub_rev (x n)] at hx
    change |C| * (‖y n-z‖+‖y n-proj V (y n)‖) + (‖y n-z‖+‖y n-x n‖) < 1 at hn
    change C * ‖z-proj V z‖ < ‖z‖
    linarith only [hk,hx,hn,norm_sub_norm_le (y n) z]
  obtain ⟨a,b,ha,hb,hab,he,hf⟩ := pair U V hI hg tol (by norm_num [tol])
  exact Link.absurd (π := π) (y := a) (z := b) ⟨ha,hb,hab,he,hf⟩

end LinearTest.Kazhdan.Upgrade
