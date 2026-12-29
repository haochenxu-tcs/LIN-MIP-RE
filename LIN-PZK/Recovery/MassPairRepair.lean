import Recovery.MassSplice

/-!
# Repairing one finite pair action while preserving the auxiliary action

A point is good when its full group multiplication table is correct
and free. Good points automatically form a union of full regular
orbits. Every point with a correct H-table in the unpadded diagonal
model is good, by the auxiliary Q label.
-/
noncomputable section
namespace LinearTest.PanelRepair
open scoped Classical

namespace Table
variable {A H X : Type} [Group A] [Group H] (P : Free A X)
    (T : A × H → X → X)

def good := {x | (∀ u v, T u (T v x) = T (u*v) x) ∧ Function.Injective (fun u => T u x)}

theorem move (v : A × H) (x : X) (hx : x ∈ good T) : T v x ∈ good T := by
  constructor
  · intro a b
    rw [hx.1 b v,hx.1,hx.1,mul_assoc]
  · intro a b he
    change T a (T v x) = T b (T v x) at he
    rw [hx.1,hx.1] at he
    exact mul_right_cancel (hx.2 he)

def restrict (h1 : ∀ x ∈ good T, T 1 x = x) : Free (A × H) (↥(good T)) where
  act u x := ⟨T u x,move _ u _ x.property⟩
  one x := Subtype.ext (h1 _ x.property)
  mul a b x := Subtype.ext (x.property.1 a b).symm
  inj x := fun _ _ h => x.property.2 (congrArg Subtype.val h)

theorem repair [Fintype X] [Fintype A] [Fintype H]
    (hd : Fintype.card (A × H) ∣ Fintype.card X)
    (ha : ∀ a, ∀ x ∈ good T, T (a,1) x = P.act a x) :
    ∃ R : Free (A × H) X, (∀ a x, R.act (a,1) x = P.act a x) ∧
      ∀ x ∈ good T, ∀ u, R.act u x = T u x := by
  have h : P.Stable (good T) := by
    intro a x hx
    rw [← ha a x hx]
    exact move T _ _ hx
  have he (x : X) (hx : x ∈ good T) : T 1 x = x := (ha 1 x hx).trans (P.one x)
  obtain ⟨R,hR,hx⟩ := P.extend hd h (restrict T he) (fun a x => ha a x x.property)
  exact ⟨R,hR,fun x hg u => hx u ⟨x,hg⟩⟩

variable (U : H → X → X)

def valid (x : X) := ∀ h k, U h (U k x) = U (h*k) x

def joint (u : A × H) (x : X) := P.act u.1 (U u.2 x)

theorem good_of_valid {Q : Type} (label : X → Q) (ρ : H → Q → Q)
    (hρ : ∀ z, Function.Injective (fun h => ρ h z))
    (hcomm : ∀ a h x, U h (P.act a x) = P.act a (U h x))
    {x : X} (hfree : ∀ a h, label (P.act a (U h x)) = ρ h (label x))
    (hx : valid U x) : x ∈ good (joint P U) := by
  constructor
  · rintro ⟨a,h⟩ ⟨b,k⟩
    change P.act a (U h (P.act b (U k x))) = P.act (a*b) (U (h*k) x)
    rw [hcomm,hx h k,P.mul]
  · rintro ⟨a,h⟩ ⟨b,k⟩ he
    change P.act a (U h x) = P.act b (U k x) at he
    have he' := congrArg label he
    rw [hfree,hfree] at he'
    obtain rfl : h = k := hρ _ he'
    exact Prod.ext (P.inj (U h x) he) rfl

/-- Exact pair repair with arbitrary padding outside the indicated
domain. The equations governing labels are needed only on the domain. -/
theorem repair_pair [Fintype X] [Fintype A] [Fintype H] {Q : Type}
    (hd : Fintype.card (A × H) ∣ Fintype.card X)
    (h1 : Function.Injective (U 1)) (hcomm : ∀ a h x, U h (P.act a x) = P.act a (U h x))
    (S : Set X) (label : X → Q) (ρ : H → Q → Q)
    (hρ : ∀ z, Function.Injective (fun h => ρ h z))
    (hfree : ∀ x ∈ S, ∀ a h, label (P.act a (U h x)) = ρ h (label x)) :
    ∃ R : Free (A × H) X, (∀ a x, R.act (a,1) x = P.act a x) ∧
      ∀ x ∈ S, valid U x → ∀ h, R.act (1,h) x = U h x := by
  have ha (a : A) (x : X) (hx : x ∈ good (joint P U)) :
      joint P U (a,1) x = P.act a x := by
    have h := hx.1 (1,1) (1,1)
    simp only [joint,Prod.fst_mul,Prod.snd_mul,one_mul,P.one] at h
    exact congrArg (P.act a) (h1 h)
  obtain ⟨R,hR,he⟩ := repair P _ hd ha
  refine ⟨R,hR,fun x hs hx h => ?_⟩
  rw [he x (good_of_valid P U label ρ hρ hcomm (hfree x hs) hx)]
  exact P.one _

end Table

namespace Free
variable {A H X : Type} [Group A] [Group H] [Fintype A] [Fintype H] [Fintype X]

/-- Equivariant gluing of two repaired panel actions. If they agree
on one point for every panel element, the gluing fixes that point. -/
theorem glue (P Q : Free (A × H) X) (ha : ∀ a x, P.act (a,1) x = Q.act (a,1) x) :
    ∃ e : Equiv.Perm X, (∀ a x, e (P.act (a,1) x) = P.act (a,1) (e x)) ∧
      (∀ h x, e (P.act (1,h) x) = Q.act (1,h) (e x)) ∧
      ∀ x, (∀ h, P.act (1,h) x = Q.act (1,h) x) → e x = x := by
  obtain ⟨e,he,hx⟩ := P.matching Q
  refine ⟨e,fun a x => (he (a,1) x).trans (ha a _).symm,fun h => he (1,h),?_⟩
  intro x h
  apply hx
  rintro ⟨a,u⟩
  have hh : ((a,1) : A × H) * (1,u) = (a,u) := by simp
  rw [← hh,P.mul,Q.mul,h u,ha]

end Free
end LinearTest.PanelRepair
