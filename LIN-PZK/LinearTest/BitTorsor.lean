import LinearTest.BitGame

/-!
# Free root coordinates for the six-copy honest signal (P (2.1))

An auxiliary regular coordinate makes each individual root action free
even when the coefficient representation has a kernel. Projection to the
dual intertwines this action with the very same shears as in BitGame.
This extension concerns one root at a time.
-/
noncomputable section
namespace LinearTest.BitGame
open Multiplicative Equiv

variable {G X J A : Type} [Group G] {p : ℕ} [Fact p.Prime] {ρ : G →* Perm X}
  [AddCommGroup A] (i : Three) (T : A →+ Entry p ρ J)

abbrev Dual (p : ℕ) [Fact p.Prime] (ρ : G →* Perm X) (J : Type) :=
  Space p ρ J →ₗ[K p] K p

def torsor : Multiplicative A →* Perm (Dual p ρ J × A) where
  toFun a := Equiv.prodCongr (Affine.dual (Affine.root i (next i) (next_ne i) T) a)
    (Equiv.addLeft a.toAdd)
  map_one' := by
    apply Equiv.ext
    intro x
    simp [Equiv.prodCongr_apply]
  map_mul' := by
    intro a b
    apply Equiv.ext
    intro x
    simp [Equiv.prodCongr_apply,add_assoc]
    rfl

theorem torsor_coord (a : A) (x : Dual p ρ J × A) :
    (torsor i T (ofAdd a) x).2 = a + x.2 := rfl

theorem torsor_free (x : Dual p ρ J × A) :
    Function.Injective (fun a : A => torsor i T (ofAdd a) x) := by
  intro a b h
  exact add_right_cancel (show a + x.2 = b + x.2 from congrArg Prod.snd h)

theorem torsor_proj (a : A) (x : Dual p ρ J × A) :
    (torsor i T (ofAdd a) x).1 = Affine.dual (lin p ρ J) (shear p ρ i (T a)) x.1 := by
  have h : (Affine.root i (next i) (next_ne i) T).toHomUnits (ofAdd a) =
      shear p ρ i (T a) := Units.ext rfl
  rw [← h]
  rfl

def color (x : Dual p ρ J × A) : K p := x.1 (marked p ρ J)

theorem torsor_affine [Module (K p) A] (x : Dual p ρ J × A) :
    ∃ L : A →ₗ[K p] K p, ∀ a, color (torsor i T (ofAdd a) x) = color x + L a :=
  Affine.root_affine i (next i) (next_ne i) T (marked p ρ J) x.1

theorem torsor_second [Module (K p) A] (a b : Multiplicative A) :
    Affine.delta (torsor i T) a (Affine.delta (torsor i T) b color) = 0 :=
  (Affine.test_iff_affine (torsor i T) color).mpr (torsor_affine i T) a b

end LinearTest.BitGame
