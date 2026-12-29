import Advance.ExpandFree

/-! # Equivariant completion on whole free orbits -/
noncomputable section
namespace LinearTest.Expand
open Filter Hamming ExpanderMass Decomp Equiv Finset ChartsRecovery
open scoped Classical Topology BigOperators

section
variable {A Y : Type} [Group A] [Fintype A] [Fintype Y]
    (P : PanelRepair.Free A Y) (R : Y → Y → Prop)

theorem complete_equivariant
    (hl : ∀ x x' y, R x y → R x' y → x = x')
    (hr : ∀ x y y', R x y → R x y' → y = y')
    (ha : ∀ a x y, R x y → R (P.act a x) (P.act a y)) :
    ∃ s : Perm Y, (∀ a x, s (P.act a x) = P.act a (s x)) ∧
      ∀ x y, R x y → s x = y := by
  let S := {x | ∃ y, R x y}
  let T := {y | ∃ x, R x y}
  have hs : P.Stable S := by
    rintro a x ⟨y,h⟩
    exact ⟨_,ha a x y h⟩
  have ht : P.Stable T := by
    rintro a y ⟨x,h⟩
    exact ⟨_,ha a x y h⟩
  let f (x : S) : T := ⟨x.property.choose, x.val, x.property.choose_spec⟩
  have hR (x : S) : R x.val (f x).val := x.property.choose_spec
  have hi : Function.Bijective f := by
    constructor
    · intro x y e
      exact Subtype.ext (hl x.val y.val _ (hR x) (by rw [e]; exact hR y))
    · rintro ⟨y,x,hx⟩
      exact ⟨⟨x,y,hx⟩,Subtype.ext (hr x _ y (hR ⟨x,y,hx⟩) hx)⟩
  let e := Equiv.ofBijective f hi
  have hc : Fintype.card ↥(Sᶜ : Set Y) = Fintype.card ↥(Tᶜ : Set Y) := by
    have hS := Fintype.card_congr (Equiv.Set.sumCompl S)
    have hT := Fintype.card_congr (Equiv.Set.sumCompl T)
    rw [Fintype.card_sum,Fintype.card_congr e] at hS
    rw [Fintype.card_sum] at hT
    exact Nat.add_left_cancel (hS.trans hT.symm)
  obtain ⟨g,hg⟩ := (P.restrict hs.complement).conjugate (P.restrict ht.complement) hc
  let s := (Equiv.Set.sumCompl S).symm.trans
    ((Equiv.sumCongr e g).trans (Equiv.Set.sumCompl T))
  have hon (x : Y) (hx : x ∈ S) : R x (s x) := by
    simp only [s,Equiv.trans_apply,Equiv.Set.sumCompl_symm_apply_of_mem hx,
      Equiv.sumCongr_apply,Sum.map_inl,Equiv.Set.sumCompl_apply_inl]
    exact hR ⟨x,hx⟩
  have hoff (x : Y) (hx : x ∉ S) : s x = (g ⟨x,hx⟩).val := by
    simp only [s,Equiv.trans_apply,Equiv.Set.sumCompl_symm_apply_of_not_mem hx,
      Equiv.sumCongr_apply,Sum.map_inr,Equiv.Set.sumCompl_apply_inr]
  refine ⟨s,?_,fun x y h => hr _ _ _ (hon x ⟨y,h⟩) h⟩
  intro a x
  by_cases hx : x ∈ S
  · exact hr _ _ _ (hon _ (hs a x hx)) (ha a x _ (hon x hx))
  · rw [hoff _ (hs.complement a x hx),hoff _ hx]
    exact congrArg Subtype.val (hg a ⟨x,hx⟩)

end

section
variable {A Y : Type} [Group A] [Fintype A] (W : A →* Perm Y) (s : Perm Y)

def agrees (x y : Y) := (𝔼 a, Stabilizer.loss W s x y a) < 1/2

theorem agrees_unique {x y z t : Y} (h : agrees W s x y) (h' : agrees W s z t) :
    x = z ↔ y = t := by
  have he : ∃ a, s (W a x) = W a y ∧ s (W a z) = W a t := by
    by_contra! hn
    have hb : (1:ℝ) ≤ 𝔼 a, (Stabilizer.loss W s x y a + Stabilizer.loss W s z t a) := by
      apply le_expect univ_nonempty
      intro a _
      rw [Stabilizer.loss,Stabilizer.loss]
      by_cases hh : s (W a x) = W a y
      · rw [Stability.fail_ne (hn a hh)]
        exact le_add_of_nonneg_left (Stability.fail_nonneg _ _)
      · rw [Stability.fail_ne hh]
        exact le_add_of_nonneg_right (Stability.fail_nonneg _ _)
    rw [expect_add_distrib] at hb
    unfold agrees at *
    linarith
  obtain ⟨b,hb,hb'⟩ := he
  rw [← (W b).injective.eq_iff,← s.injective.eq_iff,hb,hb',(W b).injective.eq_iff]

theorem agrees_action (a : A) (x y : Y) (h : agrees W s x y) :
    agrees W s (W a x) (W a y) := by
  have he : (𝔼 b, Stabilizer.loss W s (W a x) (W a y) b) =
      𝔼 b, Stabilizer.loss W s x y b := by
    refine Fintype.expect_equiv (Equiv.mulRight a) _ _ (fun b => ?_)
    simp only [Stabilizer.loss,Equiv.coe_mulRight,map_mul,Perm.mul_apply]
  rwa [agrees,he]

theorem agrees_free (x y : Y) (h : agrees W s x y) (hx : x ∈ locus W) :
    y ∈ locus W := by
  intro a ha
  exact hx a ((agrees_unique W s (agrees_action W s a x y h) h).mpr ha)

variable [Fintype Y]

theorem repair_arrow :
    ∃ t : Perm Y, (∀ a x, t (W a x) = W a (t x)) ∧
      ∀ x ∈ locus W, agrees W s x (s x) → t x = s x := by
  obtain ⟨f,hf,hR⟩ := complete_equivariant (freeAction W)
    (fun x y => agrees W s x.val y.val)
    (fun _ _ _ h h' => Subtype.ext ((agrees_unique W s h h').mpr rfl))
    (fun _ _ _ h h' => Subtype.ext ((agrees_unique W s h h').mp rfl))
    (fun a _ _ h => agrees_action W s a _ _ h)
  let e := Equiv.Set.sumCompl (locus W)
  let t := e.symm.trans ((Equiv.sumCongr f (Equiv.refl _)).trans e)
  have hon (x : Y) (hx : x ∈ locus W) : t x = (f ⟨x,hx⟩).val := by
    simp only [t,e,Equiv.trans_apply,Equiv.Set.sumCompl_symm_apply_of_mem hx,
      Equiv.sumCongr_apply,Sum.map_inl,Equiv.Set.sumCompl_apply_inl]
  have hoff (x : Y) (hx : x ∉ locus W) : t x = x := by
    simp only [t,e,Equiv.trans_apply,Equiv.Set.sumCompl_symm_apply_of_not_mem hx,
      Equiv.sumCongr_apply,Sum.map_inr,Equiv.Set.sumCompl_apply_inr,Equiv.refl_apply]
  refine ⟨t,?_,?_⟩
  · intro a x
    by_cases hx : x ∈ locus W
    · rw [hon _ ((locus_stable W a x).mp hx),hon _ hx]
      exact congrArg Subtype.val (hf a ⟨x,hx⟩)
    · rw [hoff _ (mt (locus_stable W a x).mpr hx),hoff _ hx]
  · intro x hx h
    rw [hon _ hx]
    exact congrArg Subtype.val (hR ⟨x,hx⟩ ⟨s x,agrees_free W s _ _ h hx⟩ h)

end
end LinearTest.Expand
