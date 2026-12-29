import LinearTest.TagAction
import Mathlib.GroupTheory.SemidirectProduct

/-!
# Honest phases and their translates (P §§1.2,2.1,2.2)

Writing a p-th root phase as an element of the cyclic group keeps its
exponent exact. The model is a finite permutation group whenever the
point set, external group, and row index set are finite.
-/
noncomputable section
namespace LinearTest.Tag
open Equiv SemidirectProduct

variable {p : ℕ} {F D X : Type}

theorem finite_space [Finite F] [Finite D] [Finite X] [NeZero p] :
    Finite (Space p F D X) := by
  letI : Finite (RingOf p F) :=
    Finite.of_equiv (F → ZMod p) Finsupp.equivFunOnFinite.symm
  unfold Space Basis Row
  infer_instance

def phase (f : X → ZMod p) : Perm (Space p F D X) where
  toFun x := (x.1, x.2 + f x.1.1)
  invFun x := (x.1, x.2 - f x.1.1)
  left_inv x := by simp
  right_inv x := by simp

theorem phase_mul (f h : X → ZMod p) :
    phase (F := F) (D := D) f * phase h = phase (f + h) := by
  ext1 x
  change (x.1,x.2 + h x.1.1 + f x.1.1) = (x.1,x.2 + (f+h) x.1.1)
  simp only [Pi.add_apply,add_assoc,add_left_comm,add_comm]

theorem phase_zero : phase (F := F) (D := D) (0 : X → ZMod p) = 1 := by
  ext1 x
  change (x.1,x.2 + 0) = x
  simp

theorem phase_injective : Function.Injective (phase (F := F) (D := D) (p := p) (X := X)) := by
  intro f h he
  funext x
  have e := congrArg (fun a : Perm (Space p F D X) => (a ((x,0),0)).2) he
  change 0 + f x = 0 + h x at e
  simpa using e

theorem phase_iff (f : X → ZMod p) :
    phase (F := F) (D := D) f = 1 ↔ f = 0 := by
  rw [← phase_zero, (phase_injective (F := F) (D := D)).eq_iff]

theorem phase_pow (f : X → ZMod p) (a : ℕ) :
    phase (F := F) (D := D) f ^ a = phase (fun x => (a : ZMod p) * f x) := by
  induction a with
  | zero => rw [pow_zero]; simp only [Nat.cast_zero,zero_mul]; exact phase_zero.symm
  | succ a ih =>
    rw [pow_succ, ih, phase_mul]
    congr 1
    funext x
    simp [add_mul]

theorem phase_order [Fact p.Prime] (f : X → ZMod p) (hf : f ≠ 0) :
    orderOf (phase (F := F) (D := D) f) = p := by
  apply orderOf_eq_prime
  · rw [phase_pow,phase_iff]
    funext x
    simp
  · exact mt (phase_iff f).mp hf

variable [Group F] (ρ : F →* Perm X) (f : X → ZMod p)

theorem phase_conj (g : F) :
    extAction ρ p D g * phase f * (extAction ρ p D g)⁻¹ =
      phase (fun x => f (ρ g⁻¹ x)) := by
  ext1 x
  rw [Perm.mul_apply, Perm.mul_apply, ← map_inv, ext_apply, ext_apply]
  change ((ρ g (ρ g⁻¹ x.1.1),x.1.2),x.2 + f (ρ g⁻¹ x.1.1)) =
    ((x.1.1,x.1.2),x.2 + f (ρ g⁻¹ x.1.1))
  rw [map_inv,Perm.apply_inv_self]

theorem phase_pow_conj [NeZero p] (g : F) (a : ZMod p) :
    extAction ρ p D g * phase f ^ a.val * (extAction ρ p D g)⁻¹ =
      phase (fun x => a * f (ρ g⁻¹ x)) := by
  rw [phase_pow, phase_conj, ZMod.natCast_zmod_val]

def polynomial {G : Type} [Group G] (u : F →* G) (y : G)
    (l : List (F × ZMod p)) : G :=
  (l.map fun a => u a.1 * y ^ a.2.val * (u a.1)⁻¹).prod

def eval (l : List (F × ZMod p)) : X → ZMod p :=
  fun x => (l.map fun a => a.2 * f (ρ a.1⁻¹ x)).sum

theorem polynomial_eq [NeZero p] (l : List (F × ZMod p)) :
    polynomial (extAction ρ p D) (phase f) l = phase (eval ρ f l) := by
  induction l with
  | nil =>
    change 1 = _
    exact phase_zero.symm
  | cons a l ih =>
    change (extAction ρ p D a.1 * (phase f)^a.2.val * (extAction ρ p D a.1)⁻¹) * polynomial _ _ l = _
    rw [ih,phase_pow_conj,phase_mul]
    rfl

theorem polynomial_iff [NeZero p] (D : Type) (l : List (F × ZMod p)) :
    polynomial (extAction ρ p D) (phase f) l = 1 ↔ eval ρ f l = 0 := by
  rw [polynomial_eq,phase_iff]

variable [Fintype D] [DecidableEq D]

theorem act_center (z : RingOf p F) :
    act (D := D) ρ f (Block.center z) = phase (fun x => functional ρ f x z) := by
  ext1 x
  change step ρ f (Block.center z)⁻¹ x = (x.1, x.2 + functional ρ f x.1.1 z)
  rw [Block.center_inv]
  simp [step, Block.move_center, Block.increment_center]

theorem act_center_one :
    act (D := D) ρ f (Block.center 1) = phase f := by
  rw [act_center]
  simp only [functional_one]

abbrev Joint (p : ℕ) (F D : Type) [Group F] [Fintype D] [DecidableEq D] :=
  SemidirectProduct (Parabolic p F D) F (Block.action (letter p F))

def joint : Joint p F D →* Perm (Space p F D X) :=
  lift (act ρ f) (extAction ρ p D) (fun g => by
    ext1 t
    exact (conjugate ρ f g t).symm)

theorem joint_mark :
    joint (D := D) ρ f (inl (Block.center 1)) = phase f := by
  rw [joint, lift_inl, act_center_one]

theorem joint_external (g : F) :
    joint (D := D) ρ f (inr g) = extAction ρ p D g := by
  rw [joint, lift_inr]

end LinearTest.Tag
