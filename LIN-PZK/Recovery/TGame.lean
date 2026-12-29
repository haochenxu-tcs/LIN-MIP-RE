import Recovery.TRoot
import Recovery.TExchange

/-! # Passing from opposite root subgroups to the elementary group

First use the involutions given by a diagonal sign and its products
with shears in the upper left block. Then use a signed swap to get a
lower-left shear, and the commutator formula to get the remaining one.
All estimates are uniform in the coefficients in the ring. -/
noncomputable section
namespace LinearTest.Kazhdan.Upgrade
open RelativeT Filter
open scoped Topology InnerProductSpace

variable {R E : Type} [Ring R] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (π : EL₃ R →* E ≃ₗᵢ[ℂ] E)

abbrev M₁ (R : Type) [Ring R] := both (a (R := R)) b
abbrev M₂ (R : Type) [Ring R] := both (c (R := R)) d

theorem roots₁ : Roots (a (R := R)) b := ⟨rootAt_add _,rootAt_add _,ab⟩
theorem roots₂ : Roots (c (R := R)) d := ⟨rootAt_add _,rootAt_add _,cd⟩

section Length
variable [CompleteSpace E]
theorem hA (x : R) : Short π (M₁ R) (M₂ R) (a x) 1 := shortA (.inl ⟨x,rfl⟩)
theorem hB (x : R) : Short π (M₁ R) (M₂ R) (b x) 1 := shortA (.inr ⟨x,rfl⟩)
theorem hC (x : R) : Short π (M₁ R) (M₂ R) (c x) 1 := shortB (.inl ⟨x,rfl⟩)
theorem hD (x : R) : Short π (M₁ R) (M₂ R) (d x) 1 := shortB (.inr ⟨x,rfl⟩)

theorem short_t : Short π (M₁ R) (M₂ R) (t R) 6 := by
  have u := ((hA π 1).mul (hC π (-1))).mul (hA π 1)
  rw [t,pow_two]
  exact (u.mul u).mono (by norm_num)

theorem short_w : Short π (M₁ R) (M₂ R) (w R) 10 :=
  ((short_t π).mul (((hB π 1).mul (hD π (-1))).mul (hB π 1))).mono (by norm_num)

end Length

theorem fix_switch {g h k : EL₃ R} {x : E} (e : g*h = k*g) (hx : π h x = x) :
    π k (π g x) = π g x := by rw [← act_mul,← e,act_mul,hx]

theorem fix_comm {g h : EL₃ R} {x : E} (e : Commute g h) (hx : π h x = x) :
    π h (π g x) = π g x := fix_switch π e.eq hx

theorem fix_step {g h k : EL₃ R} {x : E} (e : g*h = k*h*g) (ec : Commute g k)
    (hk : π k x = x) (hx : π h x = x) : π h (π g x) = π g x := by
  apply (π k).injective
  rw [fix_comm π ec hk,← act_mul,← act_mul,← e,act_mul,hx]

theorem preserve_t : Preserves π (M₁ R) (t R) ∧ Preserves π (M₂ R) (t R) := by
  constructor
  · intro x hx
    obtain ⟨hu,hv⟩ := (both_iff π).mp hx
    exact (both_iff π).mpr ⟨fun i => fix_switch π (ta i).symm (hu _),
      fun i => fix_switch π (tb i).symm (hv _)⟩
  · intro x hx
    obtain ⟨hu,hv⟩ := (both_iff π).mp hx
    exact (both_iff π).mpr ⟨fun i => fix_switch π (tc i).symm (hu _),
      fun i => fix_switch π (td i).symm (hv _)⟩

theorem preserve_e (r : R) :
    Preserves π (M₁ R) (e r) ∧ Preserves π (M₂ R) (e r) := by
  constructor
  · intro x hx
    obtain ⟨hu,hv⟩ := (both_iff π).mp hx
    exact (both_iff π).mpr ⟨fun i => fix_comm π (ea r i) (hu i),
      fun i => fix_step π (eb r i) (ea _ _) (hu _) (hv _)⟩
  · intro x hx
    obtain ⟨hu,hv⟩ := (both_iff π).mp hx
    exact (both_iff π).mpr ⟨fun i => fix_step π (ec r i) (ed _ _) (hv _) (hu _),
      fun i => fix_comm π (ed r i) (hv i)⟩

theorem preserve_f (r : R) :
    Preserves π (M₁ R) (f r) ∧ Preserves π (M₂ R) (f r) := by
  constructor
  · intro x hx
    obtain ⟨hu,hv⟩ := (both_iff π).mp hx
    exact (both_iff π).mpr ⟨fun i => fix_step π (fa r i) (fb _ _) (hv _) (hu _),
      fun i => fix_comm π (fb r i) (hv i)⟩
  · intro x hx
    obtain ⟨hu,hv⟩ := (both_iff π).mp hx
    exact (both_iff π).mpr ⟨fun i => fix_comm π (fc r i) (hu i),
      fun i => fix_step π (fd r i) (fc _ _) (hu _) (hv _)⟩

variable [CompleteSpace E] {π} {y z : E}

theorem Link.middle (h : Link π (M₁ R) (M₂ R) y z) (k : EL₃ R)
    (hk : Short π (M₁ R) (M₂ R) k 4)
    (hp : Preserves π (M₁ R) k ∧ Preserves π (M₂ R) k)
    (he : k * t R = t R * k⁻¹) :
    δ π k y ≤ side ∧ δ π k z ≤ side := by
  have ht := preserve_t π
  obtain ⟨h₁,h₂⟩ := h.invol ((short_t π).mono (by norm_num)) tt ht.1 ht.2
  have hi : k * t R * (k * t R) = 1 := by
    rw [← mul_assoc,he,mul_assoc _ k⁻¹,inv_mul_cancel,mul_one,tt]
  obtain ⟨h₃,h₄⟩ := h.invol ((hk.mul (short_t π)).mono (by norm_num)) hi
    (hp.1.mul ht.1) (hp.2.mul ht.2)
  have heq : k * t R * t R = k := by rw [mul_assoc,tt,mul_one]
  have e₁ := δ_mul π (k*t R) (t R) y
  have e₂ := δ_mul π (k*t R) (t R) z
  rw [heq] at e₁ e₂
  unfold side
  unfold radius at *
  constructor <;> linarith

theorem Link.e_side (h : Link π (M₁ R) (M₂ R) y z) (r : R) :
    δ π (e r) y ≤ side ∧ δ π (e r) z ≤ side := by
  refine h.middle _ ?_ (preserve_e π r) ?_
  · rw [e_word]
    exact ((((hA π r).mul (hD π 1)).mul (hA π r).inv).mul (hD π 1).inv).mono (by norm_num)
  · rw [te]
    exact congrArg (fun g => t R * g) (rootAt_inv _ r).symm

theorem Link.f_side (h : Link π (M₁ R) (M₂ R) y z) (r : R) :
    δ π (f r) y ≤ side ∧ δ π (f r) z ≤ side := by
  refine h.middle _ ?_ (preserve_f π r) ?_
  · rw [f_word]
    exact ((((hB π r).mul (hC π 1)).mul (hB π r).inv).mul (hC π 1).inv).mono (by norm_num)
  · rw [tf]
    exact congrArg (fun g => t R * g) (rootAt_inv _ r).symm

theorem Link.swap_bound (h : Link π (M₁ R) (M₂ R) y z) : ‖π (w R) z-y‖ ≤ 1/40 := by
  obtain ⟨ha,hb⟩ := (both_iff π).mp h.left
  obtain ⟨hc,hd⟩ := (both_iff π).mp h.right
  obtain ⟨hy,hz⟩ := h.controls (short_w π)
  have hx : ‖π (w R) z-y‖ ≤ 25 := by
    have he := norm_sub_le_norm_sub_add_norm_sub (π (w R) z) z y
    rw [norm_sub_rev z y,h.unit] at he
    unfold δ at hz
    linarith
  have hw : ‖π (w R) y-z‖ ≤ 25 := by
    have he := norm_sub_le_norm_sub_add_norm_sub (π (w R) y) y z
    rw [h.unit] at he
    unfold δ at hy
    linarith
  refine (h.small (short_w π) _ _ (2*side) (1/500) (by norm_num [side]) (by norm_num)
    (by norm_num [tol,side]) hx hw ?_ ?_ ?_ ?_).trans (by norm_num [side])
  · apply both_near π roots₁ _ side
    · intro i
      rw [δ,map_sub,ha,sub_sub_sub_cancel_right]
      exact (δ_conj π _ _ _ (wa i) z).trans_le (h.e_side _).2
    · intro i
      rw [δ,map_sub,hb,sub_sub_sub_cancel_right]
      exact (δ_conj π _ _ _ (wb i) z).trans_le (by simp [δ,hd,side])
  · apply both_near π roots₂ _ side
    · intro i
      rw [δ,map_sub,hc,sub_sub_sub_cancel_right]
      exact (δ_conj π _ _ _ (wc i) y).trans_le (h.f_side _).1
    · intro i
      rw [δ,map_sub,hd,sub_sub_sub_cancel_right]
      exact (δ_conj π _ _ _ (wd i) y).trans_le (by simp [δ,hb,side])
  · rw [show y-z+(π (w R) z-y-(π (w R) y-z)) = π (w R) (z-y) by rw [map_sub]; abel,
      LinearIsometryEquiv.norm_map,norm_sub_rev,h.unit]
  · rw [map_sub,← act_mul,ww,map_one]
    change ‖z-π (w R) y + (π (w R) z-y)‖ ≤ _
    exact le_of_eq (congrArg norm (by abel))

theorem Link.absurd (h : Link π (M₁ R) (M₂ R) y z) : False := by
  have hc (i : R) : δ π (c i) y ≤ 1/19 :=
    (δ_shift π _ _ (π (w R) z)).trans (by
      rw [δ_conj π _ _ _ (wc i),norm_sub_rev y]
      have he := (h.f_side (-i)).2
      unfold side at he
      linarith only [he,h.swap_bound])
  have hd (i : R) : δ π (d i) y ≤ 1/8 := by
    rw [d_word]
    refine (δ_mul _ _ _ _).trans ((add_le_add
      ((δ_mul _ _ _ _).trans (add_le_add (δ_mul _ _ _ _) le_rfl)) le_rfl).trans ?_)
    rw [δ_inv,δ_inv]
    have he := (h.e_side 1).1
    unfold side at he
    linarith only [hc i,he]
  have hn := both_near π roots₂ y (1/8) (fun i => (hc i).trans (by norm_num)) hd
  have hp := h.angleB
  rw [map_sub,proj_self _ h.right] at hp
  have ht := norm_sub_le_norm_sub_add_norm_sub y (proj (F π (M₂ R)) y) z
  rw [h.unit] at ht
  unfold tol at hp
  linarith only [hp,ht,hn]

end LinearTest.Kazhdan.Upgrade
