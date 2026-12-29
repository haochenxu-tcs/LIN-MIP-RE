import Recovery.TFix

/-! # Orthogonal differences in decreasing families of subspaces -/
noncomputable section
namespace LinearTest.Kazhdan.Upgrade
open Finset
open scoped InnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def layer (U V : Space E) [CompleteSpace U] [CompleteSpace V] (x : E) :=
  proj U x - proj V x

theorem ip_re (x : E) : (⟪x,x⟫_ℂ).re = ‖x‖^2 := (norm_sq_eq_re_inner (𝕜 := ℂ) x).symm

section
variable {U V : Space E} [CompleteSpace U] [CompleteSpace V]

theorem in_layer (h : V ≤ U) (x : E) : layer U V x ∈ U :=
  U.sub_mem (proj_mem _ _) (h (proj_mem _ _))

theorem out_layer (h : V ≤ U) (x : E) : layer U V x ∈ Vᗮ := by
  rw [Submodule.mem_orthogonal']
  intro y hy
  rw [layer,inner_sub_left,proj_pair U _ (h hy),proj_pair V _ hy,sub_self]

theorem layer_pair {x y : E} (hu : y ∈ U) (hv : y ∈ Vᗮ) :
    ⟪layer U V x,y⟫_ℂ = ⟪x,y⟫_ℂ := by
  rw [layer,inner_sub_left,proj_pair U _ hu,
    (Submodule.mem_orthogonal _ _).mp hv _ (proj_mem _ _),sub_zero]

theorem layer_re (h : V ≤ U) (x : E) :
    (⟪x,layer U V x⟫_ℂ).re = ‖layer U V x‖^2 := by
  rw [← layer_pair (in_layer h x) (out_layer h x),ip_re]

theorem layer_energy (h : V ≤ U) (x : E) :
    ‖layer U V x‖^2 = ‖proj U x‖^2 - ‖proj V x‖^2 := by
  have he := (Submodule.mem_orthogonal' _ _).mp (out_layer h x) _ (proj_mem V x)
  rw [layer,inner_sub_left,sub_eq_zero] at he
  rw [layer,norm_sub_sq (𝕜 := ℂ),real_eq,he,ip_re]
  ring

theorem layer_add (x y : E) : layer U V (x+y) = layer U V x + layer U V y := by
  simp only [layer,map_add]
  abel

theorem layer_sub (x y : E) : layer U V (x-y) = layer U V x - layer U V y := by
  simp only [layer,map_sub]
  abel

end

theorem triple (x u v w : E) (hu : (⟪x,u⟫_ℂ).re = ‖u‖^2)
    (hv : (⟪x,v⟫_ℂ).re = ‖u‖^2) (hw : (⟪x,w⟫_ℂ).re = ‖u‖^2)
    (h₁ : ‖v‖ = ‖u‖) (h₂ : ‖w‖ = ‖u‖)
    (huv : ⟪u,v⟫_ℂ = 0) (huw : ⟪u,w⟫_ℂ = 0) (hvw : ⟪v,w⟫_ℂ = 0) :
    3 * ‖u‖^2 ≤ ‖x‖^2 := by
  have h := sq_nonneg ‖x-(u+v+w)‖
  rw [norm_sub_sq (𝕜 := ℂ),norm_add_sq (𝕜 := ℂ),norm_add_sq (𝕜 := ℂ),
    inner_add_left,inner_add_right,inner_add_right,h₁,h₂,huv,huw,hvw] at h
  simp only [real_eq,Complex.add_re,Complex.zero_re,hu,hv,hw] at h
  linarith only [h]

theorem shifted (x e z : E) (h : (⟪x+e,z⟫_ℂ).re = ‖z‖^2) :
    (7/4:ℝ) * ‖z‖^2 ≤ 2 * (⟪x,z⟫_ℂ).re + 4 * ‖e‖^2 := by
  have b := sq_nonneg ‖(4:ℂ) • e - z‖
  rw [norm_sub_sq (𝕜 := ℂ),real_eq,inner_smul_left,map_ofNat,Complex.mul_re,norm_smul] at b
  norm_num at b
  rw [inner_add_left,Complex.add_re] at h
  linarith only [h,b]

theorem pile {m : ℕ} (x : E) (z : Fin m → E) (ε : Fin m → ℝ)
    (hh : ∀ i, (7/4:ℝ)*‖z i‖^2 ≤ 2*(⟪x,z i⟫_ℂ).re + 4*ε i)
    (ho : ∀ i j, i < j → ⟪z i,z j⟫_ℂ = 0) :
    3 * (∑ i, ‖z i‖^2) ≤ 4 * ‖x‖^2 + 16 * ∑ i, ε i := by
  have ort (i j) (h : j ≠ i) : ⟪z i,z j⟫_ℂ = 0 := by
    rcases lt_or_gt_of_ne h with h|h
    · rw [← inner_conj_symm,ho _ _ h,map_zero]
    · exact ho _ _ h
  have hz : ‖∑ i, z i‖^2 = ∑ i, ‖z i‖^2 := by
    rw [← ip_re,sum_inner,Complex.re_sum]
    apply sum_congr rfl
    intro i _
    rw [inner_sum,sum_eq_single i,ip_re]
    · exact fun j _ => ort i j
    · simp
  have h := sum_le_sum (s := univ) (fun i _ => hh i)
  rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum] at h
  have hs := sq_nonneg ‖x - ∑ i, z i‖
  rw [norm_sub_sq (𝕜 := ℂ),real_eq,hz,inner_sum,Complex.re_sum] at hs
  linarith only [h,hs]

theorem telescopes (U : ℕ → Space E) [∀ n, CompleteSpace (U n)]
    (h : ∀ n, U (n+1) ≤ U n) (x : E) (m : ℕ) :
    (∑ n ∈ range m, ‖layer (U n) (U (n+1)) x‖^2) =
      ‖proj (U 0) x‖^2 - ‖proj (U m) x‖^2 := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ,ih,layer_energy (h m)];ring

end LinearTest.Kazhdan.Upgrade
