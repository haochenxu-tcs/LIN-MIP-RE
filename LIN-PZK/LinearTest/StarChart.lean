import LinearTest.StarPuncture
import LinearTest.RepairChart

/-! # Transfer the normalized spectral bound to surviving incidence flags -/
noncomputable section
namespace LinearTest.Repair.Flags.Chart
open Finset Star
open scoped BigOperators Classical

variable {F V E T : Type} [Fintype F] {G : Flags F V E T}
    {v : V} {p : ℕ} [Fact p.Prime] {U : Type} [AddCommGroup U]
    [Module (ZMod p) U] [Fintype U] (C : Chart G v p U)

omit [Fintype F] in
private theorem extend_real {I : Type} (key : F → I) (P : F → Prop) (f : F → ℝ)
    (hf : ∀ i j, P i → P j → key i = key j → f i = f j) :
    ∃ g : I → ℝ, ∀ i, P i → g (key i) = f i := by
  have h (x : I) : ∃ t, ∀ i, P i → key i = x → f i = t := by
    by_cases hx : ∃ i, P i ∧ key i = x
    · obtain ⟨j,hj,rfl⟩ := hx
      exact ⟨f j,fun i hi => hf i j hi hj⟩
    exact ⟨0,fun i hi hi' => (hx ⟨i,hi,hi'⟩).elim⟩
  choose g hg using h
  exact ⟨g,fun i hi => (hg _ i hi rfl).symm⟩

theorem tests (f : F → ℝ) (hf : G.Panel f) :
    ∃ X Y : W U p → ℝ, OnRows X ∧ OnLines Y ∧
      ∀ i ∈ G.star v, f i = if G.side i = 1 then X (C.θ i) else Y (C.θ i) := by
  obtain ⟨R,hR⟩ := extend_real (rkey p U ∘ C.θ)
    (fun i => i ∈ G.star v ∧ G.side i = 1) f (fun i j hi hj hk =>
      hf ((C.rows i hi.1 j hj.1 hi.2 hj.2).mpr hk))
  obtain ⟨L,hL⟩ := extend_real (lkey p U ∘ C.θ)
    (fun i => i ∈ G.star v ∧ G.side i ≠ 1) f (fun i j hi hj hk =>
      hf ((C.lines i hi.1 j hj.1 hi.2 hj.2).mpr hk))
  refine ⟨R ∘ rkey p U,L ∘ lkey p U,fun _ _ => rfl,?_,?_⟩
  · intro b w
    simp only [Function.comp_apply,lkey,line,add_smul]
    rw [show w.2.2 + b • w.1 - (w.2.1 • w.1 + b • w.1) =
      w.2.2 - w.2.1 • w.1 by abel]
  · intro i hi
    split
    · next hs => exact (hR i ⟨hi,hs⟩).symm
    · next hs => exact (hL i ⟨hi,hs⟩).symm

theorem masses (f : F → ℝ) (X Y : W U p → ℝ)
    (hx : ∀ i ∈ G.star v, f i = if G.side i = 1 then X (C.θ i) else Y (C.θ i)) :
    (𝔼 x, C.m x) * G.avg v f = (𝔼 x, C.m x * (X x + Y x))/2 ∧
    (𝔼 x, C.m x) * G.avg v (fun i => (f i)^2) =
      (𝔼 x, C.m x * ((X x)^2+(Y x)^2))/2 ∧
    (𝔼 x, C.m x) * G.avg v (fun i => f i * f (G.flip i)) =
      (𝔼 x, C.m x * (X x * Y x)) := by
  refine ⟨?_,?_,?_⟩
  · rw [← C.mass X Y]
    exact congrArg _ (expect_congr rfl hx)
  · rw [← C.mass (fun x => X x ^ 2) (fun x => Y x ^ 2)]
    congr 1
    apply expect_congr rfl
    intro i hi
    rw [hx i hi]
    split <;> rfl
  · have hc := C.mass (fun x => X x * Y x) (fun x => X x * Y x)
    simp only [ite_self,mul_add,expect_add_distrib,add_self_div_two] at hc
    rw [← hc]
    congr 1
    apply expect_congr rfl
    intro i hi
    have hj : G.flip i ∈ G.star v := by simpa only [mem_star,base_flip] using hi
    rw [hx i hi,hx (G.flip i) hj,G.side_flip,C.flip i hi]
    rcases sq_eq_one_iff.mp (G.side_sq i) with h|h <;> rw [h] <;> norm_num [mul_comm]

variable {γ η : ℝ}

theorem centered (hg : 0 < γ) (hp : 1/(p:ℝ) ≤ γ^2) (he : 0 ≤ η) (he' : η < 1)
    (hm : 0 < 𝔼 x, C.m x) (hr : Keeps row C.m η) (hl : Keeps line C.m η)
    (f : F → ℝ) (hf : G.Panel f) (h₀ : G.avg v f = 0) :
    G.avg v (fun i => f i * f (G.flip i)) ≤ beta γ η * G.avg v (fun i => (f i)^2) := by
  obtain ⟨X,Y,hX,hY,hxy⟩ := C.tests f hf
  obtain ⟨h₁,h₂,h₃⟩ := C.masses f X Y hxy
  rw [h₀,mul_zero] at h₁
  have hs := punctured hg hp he he' (fun w => by rcases C.mask w with h|h <;> linarith)
    hr hl hX hY (by linarith only [h₁])
  apply le_of_mul_le_mul_left _ hm
  rw [h₃,mul_left_comm, h₂,← mul_div_assoc]
  exact hs

/-- The local bound used in the finite, punctured incidence proof. -/
theorem upper (hg : 0 < γ) (hp : 1/(p:ℝ) ≤ γ^2) (he : 0 ≤ η) (he' : η < 1)
    (hm : 0 < 𝔼 x, C.m x) (hr : Keeps row C.m η) (hl : Keeps line C.m η)
    (f : F → ℝ) (hf : G.Panel f) :
    G.avg v (fun i => f i * f (G.flip i)) ≤ beta γ η * G.avg v (fun i => (f i)^2) +
      (1-beta γ η) * (G.avg v f)^2 := by
  let a := G.avg v f
  let g := fun i => f i - a
  have h₁ : G.Panel g := fun {_ _} hij => by simp only [g,hf hij]
  have h₂ : G.avg v g = 0 := by
    simp only [avg,g,a,expect_sub_distrib,expect_const (G.star_pos v),sub_self]
  have h := C.centered hg hp he he' hm hr hl g h₁ h₂
  have hflip := G.avg_flip v f
  simp only [avg,g,a,sub_sq,sub_mul,mul_sub,mul_assoc,expect_add_distrib,
    expect_sub_distrib,← mul_expect,← expect_mul,expect_const (G.star_pos v)] at h hflip ⊢
  rw [hflip] at h
  linarith only [h]

end LinearTest.Repair.Flags.Chart
