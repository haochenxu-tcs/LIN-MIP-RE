import LinearTest.TagBlock
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Perm

/-!
# The honest finite phase model (P §§1.2 and 2.2)

We model a monomial with p-th roots as a permutation of the basis times a
cyclic exponent. The permutation on the latter coordinate adds the phase.
Conjugation of a central tag reads the signal at the inverse translate.
-/
noncomputable section
namespace LinearTest.Tag
open Equiv

abbrev RingOf (p : ℕ) (F : Type) := MonoidAlgebra (ZMod p) F
abbrev Row (p : ℕ) (F D : Type) := D → RingOf p F
abbrev Basis (p : ℕ) (F D X : Type) := X × Row p F D
abbrev Space (p : ℕ) (F D X : Type) := Basis p F D X × ZMod p

variable {p : ℕ} {F D X : Type} [Group F] [Fintype D] [DecidableEq D]

def letter (p : ℕ) (F : Type) [Group F] := MonoidAlgebra.of (ZMod p) F
variable (ρ : F →* Perm X) (f : X → ZMod p)

def functional (x : X) : RingOf p F →ₗ[ZMod p] ZMod p :=
  Finsupp.lsum (ZMod p) (fun g : F =>
    (LinearMap.id (R := ZMod p) (M := ZMod p)).smulRight (f (ρ g x)))

theorem functional_letter (x : X) (g : F) :
    functional ρ f x (letter p F g) = f (ρ g x) := by
  unfold functional letter
  erw [MonoidAlgebra.of_apply, MonoidAlgebra.single, Finsupp.lsum_single]
  exact one_smul _ _

theorem functional_one (x : X) : functional ρ f x 1 = f x := by
  simpa using functional_letter ρ f x 1

theorem functional_shift (x : X) (g : F) (r : RingOf p F) :
    functional ρ f x (r * letter p F g) = functional ρ f (ρ g x) r := by
  induction r using MonoidAlgebra.induction_on with
  | hM h =>
    change functional ρ f x (letter p F h * letter p F g) =
      functional ρ f (ρ g x) (letter p F h)
    rw [← map_mul, functional_letter, functional_letter, map_mul]
    rfl
  | hadd r s hr hs => rw [add_mul,map_add,map_add,hr,hs]
  | hsmul a r hr => rw [smul_mul_assoc,map_smul,map_smul,hr]

abbrev Parabolic (p : ℕ) (F D : Type) [Group F] [Fintype D] [DecidableEq D] :=
  Block (RingOf p F) D

def step (t : Parabolic p F D) (x : Space p F D X) : Space p F D X :=
  ((x.1.1,t.move x.1.2), x.2 - functional ρ f x.1.1 (t.increment x.1.2))

theorem step_one (x : Space p F D X) : step ρ f 1 x = x := by
  simp [step,Block.move_one,Block.increment_one]

theorem step_mul (t v : Parabolic p F D) (x : Space p F D X) :
    step ρ f (t * v) x = step ρ f v (step ρ f t x) := by
  simp [step, Block.move_mul, Block.increment_mul, sub_add_eq_sub_sub]

def act : Parabolic p F D →* Perm (Space p F D X) where
  toFun t := {
    toFun := step ρ f t⁻¹
    invFun := step ρ f t
    left_inv := fun x => by rw [← step_mul, inv_mul_cancel, step_one]
    right_inv := fun x => by rw [← step_mul, mul_inv_cancel, step_one] }
  map_one' := by
    ext1 x
    change step ρ f (1 : Parabolic p F D)⁻¹ x = x
    rw [inv_one,step_one]
  map_mul' := by
    intro t v
    ext1 x
    change step ρ f (t*v)⁻¹ x = step ρ f t⁻¹ (step ρ f v⁻¹ x)
    rw [mul_inv_rev,step_mul]

def extAction (p : ℕ) (D : Type) : F →* Perm (Space p F D X) where
  toFun g := Equiv.prodCongr (Equiv.prodCongr (ρ g) (Equiv.refl _)) (Equiv.refl _)
  map_one' := by ext1 x; rw [map_one]; rfl
  map_mul' := by intro g h; ext1 x; rw [map_mul]; rfl

omit [Fintype D] [DecidableEq D] in
theorem ext_apply (g : F) (x : Space p F D X) :
    extAction ρ p D g x = ((ρ g x.1.1,x.1.2),x.2) := rfl

theorem conjugate (g : F) (t : Parabolic p F D) :
    extAction ρ p D g * act ρ f t * (extAction ρ p D g)⁻¹ =
      act ρ f (Block.action (letter p F) g t) := by
  ext1 x
  rw [Perm.mul_apply, Perm.mul_apply, ← map_inv, ext_apply, ext_apply]
  change ((ρ g (step ρ f t⁻¹ ((ρ g⁻¹ x.1.1, x.1.2),x.2)).1.1,
      (step ρ f t⁻¹ ((ρ g⁻¹ x.1.1, x.1.2),x.2)).1.2),
      (step ρ f t⁻¹ ((ρ g⁻¹ x.1.1, x.1.2),x.2)).2) =
    step ρ f (Block.action (letter p F) g t)⁻¹ x
  rw [← map_inv]
  change _ = step ρ f (Block.scale (letter p F g⁻¹) t⁻¹) x
  simp only [step, Block.increment_scale, functional_shift, map_inv, Perm.apply_inv_self]
  rfl

end LinearTest.Tag
