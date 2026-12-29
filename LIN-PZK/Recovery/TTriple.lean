import Recovery.TLines

/-! # Separation of three distinct directions over a single degree -/
noncomputable section
namespace LinearTest.Kazhdan.Upgrade.Lines
open RelativeT Finset
open scoped InnerProductSpace

variable {G R E : Type} [Group G] [Ring R] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {m : ℕ} (π : G →* E ≃ₗᵢ[ℂ] E) (L : Lines G R m)

theorem extendS {n : ℕ} {x : E} (h : x ∈ L.S π n)
    (a : ∀ l : List (Fin m), l.length = n → π (L.A (L.u l)) x = x)
    (b : ∀ l : List (Fin m), l.length = n → π (L.B (L.u l)) x = x) :
    x ∈ L.S π (n+1) := by
  rw [L.memS π] at *
  intro l hl
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hl) with j|j
  · exact h l j
  · exact ⟨a l j,b l j⟩

theorem pS {n : ℕ} {x : E} (hx : x ∈ L.S π n) : π L.p x ∈ L.S π n := by
  rw [L.memS π] at hx ⊢
  intro l hl
  obtain ⟨h,k⟩ := hx l hl
  exact ⟨move_shear π (L.pA _) (L.pB _) k h,move_fixed π (L.pB _).eq k⟩
theorem qS {n : ℕ} {x : E} (hx : x ∈ L.S π n) : π L.q x ∈ L.S π n := by
  rw [L.memS π] at hx ⊢
  intro l hl
  obtain ⟨h,k⟩ := hx l hl
  exact ⟨move_fixed π (L.qA _).eq h,move_shear π (L.qB _) (L.qA _) h k⟩
theorem ipS {n : ℕ} {x : E} (hx : x ∈ L.S π n) : π L.p⁻¹ x ∈ L.S π n := by
  rw [L.memS π] at hx ⊢
  intro l hl
  obtain ⟨h,k⟩ := hx l hl
  exact ⟨move_shear_back π (L.pA _) k h,move_back π (L.pB _).eq k⟩
theorem iqS {n : ℕ} {x : E} (hx : x ∈ L.S π n) : π L.q⁻¹ x ∈ L.S π n := by
  rw [L.memS π] at hx ⊢
  intro l hl
  obtain ⟨h,k⟩ := hx l hl
  exact ⟨move_back π (L.qA _).eq h,move_shear_back π (L.qB _) h k⟩

variable [CompleteSpace E]

theorem opposite {n : ℕ} {x : E} (hx : x ∈ (L.S π (n+1))ᗮ)
    (hv : x ∈ L.V π n) : x ∈ (L.U π n)ᗮ := by
  apply orth_proj hx
  have hu := (L.memPlus π).mp (proj_mem (L.U π n) x)
  have hv' : proj (L.U π n) x ∈ L.V π n :=
    proj_stable π (fun _ hb _ ha => L.comm (L.plus_sub n (.inr rfl) hb)
      (L.plus_sub n (.inl rfl) ha)) hv
  exact L.extendS π hu.1 hu.2 ((L.memPlus π).mp hv').2

theorem diagonal {n : ℕ} {x : E} (hx : x ∈ (L.S π (n+1))ᗮ)
    (hd : ∀ l : List (Fin m), l.length = n → π (L.A (L.u l)*L.B (L.u l)) x = x) :
    x ∈ (L.U π n)ᗮ ∧ x ∈ (L.V π n)ᗮ := by
  have hs (D : R → G) (h : D = L.A ∨ D = L.B) (l : List (Fin m)) (hl : l.length = n) :
      π (L.A (L.u l)) (π (L.B (L.u l)) (proj (F π (L.plus n D)) x)) =
      proj (F π (L.plus n D)) x := by
    have hc : ∀ g ∈ L.plus n D, Commute (L.A (L.u l)*L.B (L.u l)) g :=
      fun g hg => (L.comm (.inl ⟨_,rfl⟩) (L.plus_sub n h hg)).mul_left
        (L.comm (.inr ⟨_,rfl⟩) (L.plus_sub n h hg))
    rw [← act_mul,← proj_act π _ hc,hd l hl]
  constructor
  · apply orth_proj hx
    obtain ⟨h,a⟩ := (L.memPlus π).mp (proj_mem (L.U π n) x)
    refine L.extendS π h a fun l hl => ?_
    apply (π (L.A (L.u l))).injective
    exact (hs L.A (.inl rfl) l hl).trans (a l hl).symm
  · apply orth_proj hx
    obtain ⟨h,b⟩ := (L.memPlus π).mp (proj_mem (L.V π n) x)
    refine L.extendS π h (fun l hl => ?_) b
    have e := hs L.B (.inr rfl) l hl
    rw [b l hl] at e
    exact e

theorem one_third (n : ℕ) (x : E) (hp : π L.p x = x) (hq : π L.q x = x) :
    3 * ‖layer (L.U π n) (L.S π (n+1)) x‖^2 ≤
      ‖layer (L.S π n) (L.S π (n+1)) x‖^2 := by
  let u := layer (L.U π n) (L.S π (n+1)) x
  let v := π L.p u
  let w := π L.q⁻¹ v
  have hu : u ∈ L.U π n := in_layer (L.SU π n) x
  have uo : u ∈ (L.S π (n+1))ᗮ := out_layer (L.SU π n) x
  have us := L.US π n hu
  have vs : v ∈ L.S π n := L.pS π us
  have ws : w ∈ L.S π n := L.iqS π vs
  have vo : v ∈ (L.S π (n+1))ᗮ := by
    rw [Submodule.mem_orthogonal']
    intro y hy
    exact (i_move π L.p u y).trans ((Submodule.mem_orthogonal' _ _).mp uo _ (L.ipS π hy))
  have wo : w ∈ (L.S π (n+1))ᗮ := by
    rw [Submodule.mem_orthogonal']
    intro y hy
    rw [show w = π L.q⁻¹ v from rfl,i_move,inv_inv]
    exact (Submodule.mem_orthogonal' _ _).mp vo _ (L.qS π hy)
  have hd (l : List (Fin m)) (hl : l.length = n) : π (L.A (L.u l)*L.B (L.u l)) v = v := by
    rw [(L.roots.comm _ _).eq]
    exact move_fixed π (L.pA _) (((L.memPlus π).mp hu).2 l hl)
  have wv : w ∈ L.V π n :=
    (L.memPlus π).mpr ⟨ws, fun l hl => move_back π (L.qB _) (hd l hl)⟩
  obtain ⟨vu,vv⟩ := L.diagonal π vo hd
  have wu := L.opposite π wo wv
  have vp : ⟪x,v⟫_ℂ = ⟪x,u⟫_ℂ := by
    have he := (π L.p).inner_map_map x u
    rw [hp] at he
    exact he
  have wp : ⟪x,w⟫_ℂ = ⟪x,v⟫_ℂ := by
    have he := i_move π L.q x v
    rw [hq] at he
    exact he.symm
  apply triple _ u v w
  · rw [layer_pair us uo]; exact layer_re (L.SU π n) x
  · rw [layer_pair vs vo,vp]; exact layer_re (L.SU π n) x
  · rw [layer_pair ws wo,wp,vp]; exact layer_re (L.SU π n) x
  · exact (π L.p).norm_map u
  · exact ((π L.q⁻¹).norm_map v).trans ((π L.p).norm_map u)
  · exact (Submodule.mem_orthogonal _ _).mp vu _ hu
  · exact (Submodule.mem_orthogonal _ _).mp wu _ hu
  · exact (Submodule.mem_orthogonal' _ _).mp vv _ wv

end LinearTest.Kazhdan.Upgrade.Lines
