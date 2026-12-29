import Recovery.TFix

/-! # Involutions controlling an approximate shortest link -/
noncomputable section
namespace LinearTest.Kazhdan.Upgrade
open RelativeT
open scoped InnerProductSpace

variable {G R E : Type} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (π : G →* E ≃ₗᵢ[ℂ] E)

def Short (A B : Set G) (k : G) (C : ℝ) : Prop :=
  ∀ x r, 0 ≤ r → (∀ g ∈ A, δ π g x ≤ r) → (∀ g ∈ B, δ π g x ≤ r) → δ π k x ≤ C*r

variable {π} {A B : Set G} {k l : G} {C D : ℝ}

theorem Short.mul (hk : Short π A B k C) (hl : Short π A B l D) :
    Short π A B (k*l) (C+D) := by
  intro x r hr ha hb
  rw [add_mul]
  exact (δ_mul _ _ _ _).trans (add_le_add (hk _ _ hr ha hb) (hl _ _ hr ha hb))

theorem Short.inv (hk : Short π A B k C) : Short π A B k⁻¹ C := by
  intro x r hr ha hb
  rw [δ_inv]
  exact hk x r hr ha hb

theorem Short.mono (hk : Short π A B k C) (h : C ≤ D) : Short π A B k D := by
  intro x r hr ha hb
  exact (hk _ _ hr ha hb).trans (mul_le_mul_of_nonneg_right h hr)

theorem shortA (hk : k ∈ A) : Short π A B k 1 := by
  intro x r _ ha _
  rw [one_mul]
  exact ha k hk

theorem shortB (hk : k ∈ B) : Short π A B k 1 := by
  intro x r _ _ hb
  rw [one_mul]
  exact hb k hk

abbrev tol : ℝ := 1/1000000000000000000000000

structure Link (π : G →* E ≃ₗᵢ[ℂ] E) (A B : Set G) (y z : E) : Prop where
  left : y ∈ F π A
  right : z ∈ F π B
  unit : ‖y-z‖ = 1
  angleA : ‖proj (F π A) (y-z)‖ ≤ tol
  angleB : ‖proj (F π B) (y-z)‖ ≤ tol

variable {y z : E}

theorem real_pair (U : Space E) [CompleteSpace U] (d x : E) (η : ℝ) (hd : ‖d‖ = 1)
    (ha : ‖proj U d‖ ≤ tol) (hx : ‖x‖ ≤ 25) (he : ‖x-proj U x‖ ≤ η) :
    |(⟪d,x⟫_ℂ).re| ≤ tol*25 + η := by
  apply (Complex.abs_re_le_norm _).trans
  have hh : ⟪d,x⟫_ℂ = ⟪proj U d,x⟫_ℂ + ⟪d,x-proj U x⟫_ℂ := by
    rw [proj_symm,inner_sub_right,add_sub_cancel]
  rw [hh]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (norm_inner_le_norm _ _).trans (mul_le_mul ha hx (norm_nonneg _) (by norm_num [tol]))
  · apply (norm_inner_le_norm _ _).trans
    rwa [hd,one_mul]

theorem Link.controls (h : Link π A B y z) (hk : Short π A B k 10) :
    δ π k y ≤ 20 ∧ δ π k z ≤ 20 := by
  have u (g) (hg : g ∈ A) : δ π g y ≤ 2 ∧ δ π g z ≤ 2 := by
    have e := (F_iff π).mp h.left g hg
    refine ⟨by simp [δ,e],?_⟩
    simpa only [norm_sub_rev z y,h.unit,mul_one] using δ_near π g z y e
  have v (g) (hg : g ∈ B) : δ π g y ≤ 2 ∧ δ π g z ≤ 2 := by
    have e := (F_iff π).mp h.right g hg
    refine ⟨?_,by simp [δ,e]⟩
    simpa only [h.unit,mul_one] using δ_near π g y z e
  constructor
  · exact (hk y 2 (by norm_num) (fun g hg => (u g hg).1)
      (fun g hg => (v g hg).1)).trans (by norm_num)
  · exact (hk z 2 (by norm_num) (fun g hg => (u g hg).2)
      (fun g hg => (v g hg).2)).trans (by norm_num)

theorem Link.small (h : Link π A B y z) (hk : Short π A B k 10)
    (x w : E) (η ρ : ℝ) (hη : 0 ≤ η) (hρ : 0 ≤ ρ)
    (hnum : 100*tol + 4*η ≤ ρ^2)
    (hx : ‖x‖ ≤ 25) (hw : ‖w‖ ≤ 25)
    (hx' : ‖x-proj (F π A) x‖ ≤ η) (hw' : ‖w-proj (F π B) w‖ ≤ η)
    (hd : ‖(y-z)+(x-w)‖ = 1) (hinv : ‖π k x + x‖ ≤ ‖x-w‖) :
    ‖x‖ ≤ 10*η + 11*ρ := by
  have hr : ‖x-w‖ ≤ ρ := by
    have hx₂ := abs_le.mp (real_pair _ _ _ _ h.unit h.angleA hx hx')
    have hw₂ := abs_le.mp (real_pair _ _ _ _ h.unit h.angleB hw hw')
    have e := norm_add_sq (𝕜 := ℂ) (y-z) (x-w)
    rw [hd,h.unit,real_eq,inner_sub_right,Complex.sub_re] at e
    have hh : ‖x-w‖^2 ≤ ρ^2 := by linarith only [hnum,e,hx₂.1,hw₂.2]
    exact le_of_sq_le_sq hh hρ
  have hg : δ π k x ≤ 10*(2*η+2*ρ) := by
    refine hk x _ (by positivity) (fun a ha => ?_) (fun b hb => ?_)
    · exact (δ_near π _ _ _ ((F_iff π).mp (proj_mem _ x) a ha)).trans
        (by linarith only [hx',hρ])
    · have e := δ_near π _ w _ ((F_iff π).mp (proj_mem (F π B) w) b hb)
      exact (δ_shift π b x w).trans (by linarith only [hw',e,hr])
  have hp := norm_sub_le (π k x + x) (π k x - x)
  rw [show (π k x+x)-(π k x-x) = (2:ℂ) • x by rw [two_smul]; abel,
      norm_smul,show ‖(2:ℂ)‖ = 2 by norm_num] at hp
  unfold δ at hg
  linarith only [hp,hg,hinv,hr,hρ]

def Preserves (π : G →* E ≃ₗᵢ[ℂ] E) (A : Set G) (k : G) :=
  ∀ x ∈ F π A, π k x ∈ F π A

theorem Preserves.mul (hk : Preserves π A k) (hl : Preserves π A l) :
    Preserves π A (k*l) := fun x hx => by rw [act_mul]; exact hk _ (hl x hx)

abbrev radius : ℝ := 1/10000000000
abbrev side : ℝ := 1/10000000

theorem Link.invol (h : Link π A B y z) (hk : Short π A B k 10) (hk' : k*k=1)
    (ha : Preserves π A k) (hb : Preserves π B k) :
    δ π k y ≤ 11*radius ∧ δ π k z ≤ 11*radius := by
  have bound {U V : Set G} {a b : E} (he : Link π U V a b) (hs : Short π U V k 10)
      (hU : Preserves π U k) (hV : Preserves π V k) : δ π k a ≤ 11*radius := by
    obtain ⟨hx,hw⟩ := he.controls hs
    have hx' := (F π U).sub_mem (hU _ he.left) he.left
    have hw' := (F π V).sub_mem (hV _ he.right) he.right
    unfold δ at hx hw ⊢
    refine (he.small hs (π k a-a) (π k b-b) 0 radius (by norm_num)
      (by norm_num [radius]) (by norm_num [tol,radius]) (by linarith) (by linarith) ?_ ?_ ?_ ?_).trans
      (by norm_num)
    · simp [proj_self _ hx']
    · simp [proj_self _ hw']
    · rw [show a-b+(π k a-a-(π k b-b)) = π k (a-b) by rw [map_sub]; abel,
        LinearIsometryEquiv.norm_map,he.unit]
    · rw [map_sub,← act_mul,hk',map_one]
      change ‖a - π k a + (π k a-a)‖ ≤ _
      rw [show a - π k a + (π k a-a) = 0 by abel,norm_zero]
      exact norm_nonneg _
  have hs : Short π B A k 10 := fun x r hr hb ha => hk x r hr ha hb
  have hl : Link π B A z y := by
    refine ⟨h.right,h.left,(norm_sub_rev _ _).trans h.unit,?_,?_⟩
    · rw [← neg_sub y z,map_neg,norm_neg]
      exact h.angleB
    · rw [← neg_sub y z,map_neg,norm_neg]
      exact h.angleA
  exact ⟨bound h hk ha hb,bound hl hs hb ha⟩

end LinearTest.Kazhdan.Upgrade
