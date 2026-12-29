import Advance.ExpandAmbient

/-! # First-return maps preserve every symmetry of the core -/
noncomputable section
namespace LinearTest.Expand.Core
open Filter Hamming ExpanderMass Decomp Equiv Finset
open scoped Classical Topology BigOperators

variable {I Y A : Type} [Fintype I] [Fintype Y] [Group A]

theorem cycle_commute (R : Set Y) (s v : Perm Y)
    (hc : ∀ x, s (v x) = v (s x)) (hv : ∀ x, x ∈ R ↔ v x ∈ R) (x : Y) :
    cycle (· ∈ R) s (v x) = v (cycle (· ∈ R) s x) := by
  let f : Y → Prop := (· ∈ R)
  have hp (n : ℕ) : (s^n) (v x) = v ((s^n) x) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ',Perm.mul_apply,Perm.mul_apply,ih,hc]
  have hf (y) : f (v y) = f y := propext (hv y).symm
  have ht : waiting f s (v x) = waiting f s x := by
    apply le_antisymm
    · apply step_min f s (v x) (wait_pos f s x)
      rw [hp,hf,hf]
      exact step_color f s x
    · apply step_min f s x (wait_pos f s (v x))
      have ht := step_color f s (v x)
      rw [step,hp,hf,hf] at ht
      exact ht
  change (s ^ waiting f s (v x)) (v x) = v ((s ^ waiting f s x) x)
  rw [ht,hp]

def restrictAction (W : A →* Perm Y) (R : Set Y) (hR : R ⊆ locus W)
    (hi : ∀ a x, x ∈ R ↔ W a x ∈ R) : PanelRepair.Free A ↥R where
  act a x := ⟨W a x.val,(hi a x.val).mp x.property⟩
  one _ := Subtype.ext (by simp)
  mul _ _ _ := Subtype.ext (by simp)
  inj x := by
    intro a b he
    have ht : W (b⁻¹*a) x.val = x.val := by
      rw [map_mul,map_inv,Perm.mul_apply,
        (show W a x.val = W b x.val from congrArg Subtype.val he),Perm.inv_apply_self]
    exact (inv_mul_eq_one.mp ((hR x.property) _ ht)).symm

theorem finite_return [Nonempty Y] (W : A →* Perm Y) (s : I → Perm Y)
    (hc : ∀ i a x, s i (W a x) = W a (s i x))
    {h ε : ℝ} (hh : 0 < h) (he : Approx s h ε)
    (ht : 4*ε/h ≤ 1/6) (hb : density (locus W)ᶜ ≤ 2/3) :
    ∃ (R : Set Y) (P : PanelRepair.Free A ↥R) (τ : I → Perm ↥R),
      R.Nonempty ∧ 1-density R ≤ 4*ε/h ∧
      (∀ a x, (P.act a x).val = W a x.val) ∧
      (∀ j a x, τ j (P.act a x) = P.act a (τ j x)) ∧
      Expands τ (h/8) ∧ ∀ j (x : R), s j x.val ∈ R → (τ j x).val = s j x.val := by
  have hz : cut s (locus W)ᶜ = 0 := by
    apply no_cross
    exact fun i x hx => mt (preserve_locus W (s i) (hc i) x).mpr hx
  obtain ⟨R,hR,hsub,hm,hin,hv⟩ := invariant_core s hh he ht _ hb hz
  rw [compl_compl] at hsub
  have hi (a : A) : ∀ x, x ∈ R ↔ W a x ∈ R :=
    hv (W a) (fun i => hc i a) (fun x => not_congr (locus_stable W a x))
  let t := fun j => cycle (· ∈ R) (s j)
  have hs (j : I) (x : Y) : x ∈ R ↔ t j x ∈ R :=
    Iff.of_eq (cycle_color (· ∈ R) (s j) x).symm
  have hp (j : I) (x : Y) (hx : x ∈ R) (hy : s j x ∈ R) : t j x = s j x :=
    cycle_preserves (· ∈ R) (s j) x (propext (iff_of_true hy hx))
  let τ := fun j => (t j).subtypePerm (hs j)
  have hex : Expands τ (h/8) := by
    have hi' : Inner s (h/2/2) R := by rw [show h/2/2 = h/4 by ring]; exact hin
    have ht' := Decomp.expands hs hp hR hi'
    rw [show h/2/4 = h/8 by ring] at ht'
    exact ht'
  refine ⟨R,restrictAction W R hsub hi,τ,hR,hm,fun _ _ => rfl,?_,hex,
    fun j x => hp j x.val x.property⟩
  intro j a x
  exact Subtype.ext (cycle_commute R (s j) (W a) (hc j a) (hi a) x.val)

end LinearTest.Expand.Core
