import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Powerset
import Mathlib.Logic.Equiv.Prod

/-!
# Classification of finite free actions for the gluing repair

Use bundled actions so that the original and the repaired actions can
coexist on the same labelled set. The orbit decomposition is explicit
and requires no stability theorem.
-/
noncomputable section
namespace LinearTest.PanelRepair
open scoped Classical

structure Free (A X : Type) [Group A] where
  act : A → X → X
  one : ∀ x, act 1 x = x
  mul : ∀ a b x, act (a*b) x = act a (act b x)
  inj : ∀ x, Function.Injective (fun a => act a x)

namespace Free
variable {A H X Y : Type} [Group A] [Group H] (P : Free A X)

def perm (a : A) : Equiv.Perm X where
  toFun := P.act a
  invFun := P.act a⁻¹
  left_inv x := by rw [← P.mul,inv_mul_cancel,P.one]
  right_inv x := by rw [← P.mul,mul_inv_cancel,P.one]

def orbit (x : X) : Set X := Set.range fun a => P.act a x

theorem orbit_act (a : A) (x : X) : P.orbit (P.act a x) = P.orbit x := by
  ext z
  constructor
  · rintro ⟨b,rfl⟩
    exact ⟨b*a,P.mul b a x⟩
  · rintro ⟨b,rfl⟩
    exact ⟨b*a⁻¹,by dsimp only; rw [← P.mul,inv_mul_cancel_right]⟩

abbrev Classes := Set.range P.orbit

def point (c : P.Classes) := c.property.choose

theorem at_point (c : P.Classes) : P.orbit (P.point c) = c.val :=
  c.property.choose_spec

def enumerate (p : A × P.Classes) := P.act p.1 (P.point p.2)

theorem enumerate_bijective : Function.Bijective P.enumerate := by
  constructor
  · rintro ⟨a,c⟩ ⟨b,d⟩ h
    change P.act a (P.point c) = P.act b (P.point d) at h
    have he := congrArg P.orbit h
    rw [P.orbit_act,P.orbit_act,P.at_point,P.at_point] at he
    obtain rfl : c = d := Subtype.ext he
    exact Prod.ext (P.inj _ h) rfl
  · intro x
    let c : P.Classes := ⟨P.orbit x,Set.mem_range_self x⟩
    have hx : x ∈ P.orbit (P.point c) := by
      rw [P.at_point]
      exact ⟨1,P.one x⟩
    obtain ⟨a,ha⟩ := hx
    exact ⟨(a,c),ha⟩

def coords : (A × P.Classes) ≃ X := Equiv.ofBijective P.enumerate P.enumerate_bijective

theorem coords_act (a b : A) (c : P.Classes) :
    P.act a (P.coords (b,c)) = P.coords (a*b,c) :=
  (P.mul a b (P.point c)).symm

def changeSpace (e : X ≃ Y) : Free A Y where
  act a y := e (P.act a (e.symm y))
  one y := by rw [P.one,e.apply_symm_apply]
  mul a b y := by rw [P.mul,e.symm_apply_apply]
  inj y := fun _ _ h => P.inj _ (e.injective h)

def left (R : Free (A × H) X) : Free A X where
  act a x := R.act (a,1) x
  one x := R.one x
  mul a b x := by simpa using R.mul (a,1) (b,1) x
  inj x := fun _ _ h => congrArg Prod.fst (R.inj _ h)

def regular (A Y : Type) [Group A] : Free A (A × Y) where
  act a x := (a*x.1,x.2)
  one x := by simp
  mul a b x := by simp only [mul_assoc]
  inj x := fun _ _ h => mul_right_cancel (congrArg Prod.fst h)

variable [Fintype A] [Fintype X]

theorem card [Fintype (↥P.Classes)] :
    Fintype.card X = Fintype.card A * Fintype.card (↥P.Classes) := by
  rw [← Fintype.card_prod]
  exact (Fintype.card_congr P.coords).symm

include P in
theorem divides : Fintype.card A ∣ Fintype.card X := by
  letI := Fintype.ofFinite (↥P.Classes)
  exact ⟨_,P.card⟩

theorem conjugate [Fintype Y] (Q : Free A Y) (hc : Fintype.card X = Fintype.card Y) :
    ∃ e : X ≃ Y, ∀ a x, e (P.act a x) = Q.act a (e x) := by
  letI := Fintype.ofFinite (↥P.Classes)
  letI := Fintype.ofFinite (↥Q.Classes)
  have he : Fintype.card (↥P.Classes) = Fintype.card (↥Q.Classes) := by
    rw [P.card,Q.card] at hc
    exact Nat.eq_of_mul_eq_mul_left Fintype.card_pos hc
  let g := Fintype.equivOfCardEq he
  let e := P.coords.symm.trans ((Equiv.prodCongr (Equiv.refl A) g).trans Q.coords)
  refine ⟨e,?_⟩
  intro a x
  obtain ⟨⟨b,c⟩,rfl⟩ := P.coords.surjective x
  rw [P.coords_act]
  simp only [e,Equiv.trans_apply,Equiv.symm_apply_apply]
  exact (Q.coords_act a b (g c)).symm

/-- Add a commuting free factor, preserving every original A move. -/
theorem add_factor [Fintype H] (hd : Fintype.card (A × H) ∣ Fintype.card X) :
    ∃ R : Free (A × H) X, ∀ a x, R.act (a,1) x = P.act a x := by
  obtain ⟨k,hk⟩ := hd
  let R := regular (A × H) (Fin k)
  have he : Fintype.card ((A × H) × Fin k) = Fintype.card X := by
    rw [Fintype.card_prod,Fintype.card_fin,hk]
  obtain ⟨e,heq⟩ := R.left.conjugate P he
  refine ⟨R.changeSpace e,fun a x => ?_⟩
  exact (heq a (e.symm x)).trans (congrArg (P.act a) (e.apply_symm_apply x))

end Free
end LinearTest.PanelRepair
