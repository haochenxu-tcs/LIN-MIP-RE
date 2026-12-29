import Advance.BackColor

/-! # A mass gap on the original points of an expanding component

The pointwise codeword alternative is stable under both changes of the
underlying space. There is no lower bound on the mass of the component
within the ambient point set. -/
noncomputable section
namespace LinearTest.Expand
open PanelRepair Filter Finset ExpanderMass Pruning Equiv Repair BitGame Character
open scoped BigOperators Topology Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 450000
open LinearTest.Repair (ind ind_mem)

theorem signal_change {X Y Z B : Type} [CommGroup B]
    [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] [Fintype Z] [Nonempty Z]
    {p : ℕ} [Fact p.Prime] {c : ℝ} {a : Free B Y}
    (S : Slice Y B p) (hv : S.Valid a c) (hs : 0 < S.retained)
    (e : X ↪ Z) (z : Y ↪ Z) (F : Z → ZMod p) :
    |density {x | F (e x) ≠ 0} - (𝔼 i, ind (F (z (S.link i)) ≠ 0))| ≤
      density (Set.range e)ᶜ + density (Set.range z)ᶜ + (1-S.retained) := by
  let E := {x | F x ≠ 0}
  let f := fun y => ind (F (z y) ≠ 0)
  have he : (𝔼 y, f y) = density (z ⁻¹' E) := Corners.ChamberSlots.avg_ind _
  have h₁ := hv.upper f (fun y => (ind_mem _).1)
  have h₂ := hv.lower f (fun y => (ind_mem _).2) hs
  rw [he] at h₁ h₂
  haveI : Nonempty (Fin S.size) := Fin.pos_iff_nonempty.mp (hv.size hs)
  have h₃ : 0 ≤ 𝔼 i, f (S.link i) := expect_nonneg (fun _ _ => (ind_mem _).1)
  have h₄ : (𝔼 i, f (S.link i)) ≤ 1 := expect_le univ_nonempty (fun _ _ => (ind_mem _).2)
  change |density (e ⁻¹' E) - (𝔼 i, f (S.link i))| ≤ _
  have h₅ := mul_le_of_le_one_left h₃ hv.bound
  have h₆ := mul_le_mul_of_nonneg_left h₄ (sub_nonneg.mpr hv.bound)
  apply abs_le.mpr
  constructor
  · linarith only [pull_lower e E, pull_upper z E, h₁, h₆]
  · linarith only [pull_upper e E, pull_lower z E, h₂, h₅]

theorem signal_code {Y Z B : Type} [CommGroup B] [Fintype Y]
    {p : ℕ} [Fact p.Prime] {c : ℝ} {a : Free B Y}
    (S : Slice Y B p) (hv : S.Valid a c) (hs : 0 < S.retained)
    (z : Y ↪ Z) (F : Z → ZMod p) (g : Fin S.size → ZMod p) (hg : g ∈ S.code)
    (hn : g ≠ 0) :
    c ≤ repair (S.decode z g) F + (𝔼 i, ind (F (z (S.link i)) ≠ 0)) := by
  let f := F ∘ z ∘ S.link
  have h₁ := hv.min g hg hn
  have h₂ := ham_triangle g f 0
  rw [ham_symm g f] at h₂
  have h₃ : c*S.size ≤ (ham f g:ℝ) + ham f 0 :=
    hv.distance.trans (by exact_mod_cast h₁.trans h₂)
  have hp : (0:ℝ) < S.size := by exact_mod_cast hv.size hs
  rw [← le_div_iff₀ hp,add_div,LinearTest.Repair.Cover.ham_avg f 0] at h₃
  exact h₃

end LinearTest.Expand
