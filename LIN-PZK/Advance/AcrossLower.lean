import Advance.BackCover
/-! Uniform event probabilities after pullback to the finite local code. -/
noncomputable section
namespace LinearTest.Expand
open PanelRepair Filter Finset ExpanderMass Pruning Equiv Repair BitGame
open scoped BigOperators Topology Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 360000
namespace Ready
variable {J I : Type} [Fintype I] {X : ℕ → Type} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    {ε : ℕ → ℝ} {σ : ∀ i, I → Perm (X i)}
    {M : ∀ i, Marks J I (X i) (σ i) (ε i)} {h : ℝ} {k : ℕ}
    (D : Ready M h k) {p : ℕ} [Fact p.Prime]
    (S : ∀ n, Slice ↥(D.Y n) (M (n+k)).A p)
    {c : ℝ} (hv : ∀ n, (S n).Valid (D.act n) c)
    (ht : Tendsto (fun n => (S n).retained) atTop (𝓝 1))

def viewError (n : ℕ) : ℝ :=
  density (Set.range (D.e n))ᶜ + density (Set.range (D.z n))ᶜ + (1 - (S n).retained)

include ht in
theorem viewError_zero : Tendsto (D.viewError S) atTop (𝓝 0) := by
  have h₁ := D.fullRange
  have h₂ := D.subRange
  unfold FullRange at h₁ h₂
  have hx := (h₁.add h₂).add (ht.const_sub 1)
  rw [sub_self,add_zero,add_zero] at hx
  exact hx

include hv in
theorem view_bounds (n : ℕ) (hp : 0 < (S n).retained) (U : Set (X (n+k))) :
    density U ≤ density (D.view S n ⁻¹' U) + D.viewError S n ∧
    density (D.view S n ⁻¹' U) ≤ density U + D.viewError S n := by
  haveI : Nonempty (D.Z n) := ⟨(D.ne n).choose⟩
  haveI : Nonempty ↥(D.Y n) := (D.ne n).to_subtype
  haveI : Nonempty (Fin (S n).size) := ⟨⟨0,(hv n).size hp⟩⟩
  let E := (back (D.e n)) ⁻¹' U
  have he : D.e n ⁻¹' E = U := by ext; simp [E,back_inv]
  have hu := pull_upper (D.e n) E
  have hl := pull_lower (D.e n) E
  rw [he] at hu hl
  let f := fun y => LinearTest.Repair.ind (D.z n y ∈ E)
  have hc : (𝔼 y, f y) = density (D.z n ⁻¹' E) := Corners.ChamberSlots.avg_ind _
  have hf : (𝔼 i, f ((S n).link i)) = density (D.view S n ⁻¹' U) := Corners.ChamberSlots.avg_ind _
  have h₁ := (hv n).lower f (fun _ => (LinearTest.Repair.ind_mem _).2) hp
  have h₂ := (hv n).upper f (fun _ => (LinearTest.Repair.ind_mem _).1)
  rw [hc,hf] at h₁ h₂
  have hb := (hv n).bound
  have hm := mul_le_of_le_one_left (density_nonneg (D.view S n ⁻¹' U)) hb
  have hn := mul_le_of_le_one_right (sub_nonneg.mpr hb) (density_le_one (D.view S n ⁻¹' U))
  unfold viewError
  constructor
  · linarith only [hu,pull_lower (D.z n) E,h₁,hm]
  · linarith only [hl,pull_upper (D.z n) E,h₂,hn]

include hv ht in
theorem lower_all {t : ℝ} (ht' : 0 < t) :
    ∀ᶠ n in atTop, ∀ U : Set (X (n+k)), density U ≤ density (D.view S n ⁻¹' U) + t := by
  filter_upwards [ht.eventually_const_lt zero_lt_one,(D.viewError_zero S ht).eventually_lt_const ht']
    with n hn he U
  exact (D.view_bounds S hv n hn U).1.trans (add_le_add le_rfl he.le)

include hv ht in
theorem upper_all {t : ℝ} (ht' : 0 < t) :
    ∀ᶠ n in atTop, ∀ U : Set (X (n+k)), density (D.view S n ⁻¹' U) ≤ density U + t := by
  filter_upwards [ht.eventually_const_lt zero_lt_one,(D.viewError_zero S ht).eventually_lt_const ht']
    with n hn he U
  exact (D.view_bounds S hv n hn U).2.trans (add_le_add le_rfl he.le)

end Ready
end LinearTest.Expand
