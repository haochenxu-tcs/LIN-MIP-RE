import Recovery.TLines

/-! # Lowering the degree via prefix shears -/
noncomputable section
namespace LinearTest.Kazhdan.Upgrade.Lines
open RelativeT Finset
open scoped InnerProductSpace

variable {G R E : Type} [Group G] [Ring R] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {m : ℕ} (π : G →* E ≃ₗᵢ[ℂ] E) (L : Lines G R m)

variable [CompleteSpace E]

def piece (n : ℕ) (i : Fin m) (x : E) :=
  layer (L.J π n i.val) (L.J π n (i.val+1)) x

def moved (n : ℕ) (i : Fin m) (x : E) := π (L.s i)⁻¹ (L.piece π n i x)

theorem piece_in (n : ℕ) (i : Fin m) (x : E) : L.piece π n i x ∈ L.J π n i.val :=
  in_layer (L.JJ π n i.val) x

theorem piece_out (n : ℕ) (i : Fin m) (x : E) : L.piece π n i x ∈ (L.P π n i)ᗮ := by
  apply orth_proj (out_layer (L.JJ π n i.val) x)
  have h : proj (L.P π n i) (L.piece π n i x) ∈ L.J π n i.val :=
    proj_stable π (fun _ hb _ ha => L.comm (L.part_sub n i.val hb)
      (L.pick_sub n i ha)) (L.piece_in π n i x)
  obtain ⟨hs,hj⟩ := (L.memJ π).mp h
  refine (L.memJ π).mpr ⟨hs,fun j hj' => ?_⟩
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj') with hh|hh
  · exact hj _ hh
  · have eq : j = i := Fin.ext hh
    subst j
    exact proj_mem _ _

theorem moved_prefix (n : ℕ) (i j : Fin m) (x : E) (h : i < j) :
    L.moved π n j x ∈ L.P π n i := by
  have h' := ((L.memJ π).mp (L.piece_in π n j x)).2 i h
  refine (L.memP π).mpr (fun l hl => move_back π (L.sA _ _).eq ?_)
  exact (L.memP π).mp h' l hl

theorem moved_out (n : ℕ) (i : Fin m) (x : E) : L.moved π n i x ∈ (L.P π n i)ᗮ := by
  rw [Submodule.mem_orthogonal']
  intro y hy
  rw [moved,i_move,inv_inv]
  apply (Submodule.mem_orthogonal' _ _).mp (L.piece_out π n i x)
  exact (L.memP π).mpr fun l hl => move_fixed π (L.sA _ _).eq ((L.memP π).mp hy l hl)

theorem moved_pair (n : ℕ) (x : E) (i j : Fin m) (h : i < j) :
    ⟪L.moved π n i x,L.moved π n j x⟫_ℂ = 0 :=
  (Submodule.mem_orthogonal' _ _).mp (L.moved_out π n i x) _ (L.moved_prefix π n i j x h)

theorem moved_in (n : ℕ) (i : Fin m) (x : E) : L.moved π n i x ∈ L.U π n := by
  have hh := (L.memS π).mp (L.JS π n i.val (L.piece_in π n i x))
  refine (L.memPlus π).mpr ⟨(L.memS π).mpr ?_,fun l hl =>
    move_back π (L.sA _ _).eq (hh l (by omega)).1⟩
  intro l hl
  obtain ⟨ha,hb⟩ := hh l (by omega)
  exact ⟨move_back π (L.sA _ _).eq ha,
    move_shear_back π (L.sB i l) (hh (i::l) (by simp [hl])).1 hb⟩

theorem moved_shell (n : ℕ) (i : Fin m) (x : E) : L.moved π n i x ∈ (L.S π (n+1))ᗮ := by
  apply orth_proj (L.moved_out π n i x)
  let z := L.moved π n i x
  have hz : π (L.s i) z = L.piece π n i x := by
    unfold z moved
    rw [← act_mul,mul_inv_cancel,map_one]; rfl
  refine (L.memP π).mpr ?_
  intro l hl
  have hb := ((L.memS π).mp (L.JS π n i.val (L.piece_in π n i x)) l (by omega)).2
  have he : π (L.A (L.u (i::l))) z = π (L.B (L.u l)) z := by
    apply (π (L.s i)).injective
    rw [← act_mul,(L.sA _ _).eq,act_mul,hz,← act_mul,L.sB,act_mul,hz,act_mul,hb]
  have hc : ∀ g ∈ L.base (n+1), Commute (L.A (L.u (i::l))) g :=
    fun _ hg => L.comm (.inl ⟨_,rfl⟩) (L.base_sub _ hg)
  have hd : ∀ g ∈ L.base (n+1), Commute (L.B (L.u l)) g :=
    fun _ hg => L.comm (.inr ⟨_,rfl⟩) (L.base_sub _ hg)
  change π _ (proj _ z) = proj _ z
  rw [← proj_act π _ hc,he,proj_act π _ hd]
  exact ((L.memS π).mp (proj_mem _ _) l (by omega)).2

theorem moved_error (n : ℕ) (x : E) (i : Fin m) :
    (7/4:ℝ) * ‖L.moved π n i x‖^2 ≤
      2 * (⟪layer (L.U π n) (L.S π (n+1)) x,L.moved π n i x⟫_ℂ).re +
        4 * ‖layer (L.S π (n+1)) (L.S π (n+2)) (x-π (L.s i) x)‖^2 := by
  have ha := L.JS π n i.val (L.piece_in π n i x)
  have hb : L.piece π n i x ∈ (L.S π (n+2))ᗮ := by
    rw [Submodule.mem_orthogonal']
    intro y hy
    exact (Submodule.mem_orthogonal' _ _).mp (out_layer (L.JJ π n i.val) x) _
      (L.UJ π _ _ (L.SU π _ hy))
  let err := layer (L.S π (n+1)) (L.S π (n+2)) (x-π (L.s i) x)
  let z := L.piece π n i x
  have h : (⟪π (L.s i) x + err,z⟫_ℂ).re = ‖z‖^2 := by
    unfold z err
    rw [inner_add_left,layer_pair ha hb,inner_sub_left,add_sub_cancel]
    exact layer_re (L.JJ π n i.val) x
  rw [layer_pair (L.moved_in π n i x) (L.moved_shell π n i x),moved,
    LinearIsometryEquiv.norm_map,← i_move]
  exact shifted _ _ _ h

theorem moved_energy (n : ℕ) (x : E) :
    ∑ i, ‖L.moved π n i x‖^2 = ‖proj (L.S π (n+1)) x‖^2 - ‖proj (L.U π (n+1)) x‖^2 := by
  have h := telescopes (L.J π n) (L.JJ π n) x m
  simp only [moved,LinearIsometryEquiv.norm_map,piece]
  rw [← Fin.sum_univ_eq_sum_range] at h
  simpa only [L.J0 π n,L.Jm π n] using h

end LinearTest.Kazhdan.Upgrade.Lines
