import LinearTest.BitModule
import LinearTest.TagElementary

/-! # Sending block matrices to actual linear maps

A ring map into an endomorphism algebra acts entrywise. This also
handles noncommutative group algebras. Matrix products use the same
order as composition of the honest linear maps. -/
noncomputable section
namespace LinearTest.Hon.MatrixRep
open Matrix BitGame
open scoped BigOperators Classical Matrix

variable {R F W : Type} [Ring R] [Field F] [AddCommGroup W] [Module F W]
  (θ : R →+* Module.End F W) (ι : Type) [Fintype ι] [DecidableEq ι]

def act (a : Matrix ι ι R) : Module.End F (ι → W) where
  toFun x i := ∑ j, θ (a i j) (x j)
  map_add' := by
    intro x y
    funext i
    simp [Finset.sum_add_distrib]
  map_smul' := by
    intro c x
    funext i
    simp [Finset.smul_sum]

def matrix : Matrix ι ι R →+* Module.End F (ι → W) where
  toFun := act θ ι
  map_one' := by
    apply LinearMap.ext
    intro x
    funext i
    change (∑ j, θ ((1 : Matrix ι ι R) i j) (x j)) = x i
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [hj.symm]
    · simp
  map_zero' := by
    apply LinearMap.ext
    intro x
    funext i
    simp [act]
  map_add' := by
    intro a b
    apply LinearMap.ext
    intro x
    funext i
    simp [act,Finset.sum_add_distrib]
  map_mul' := by
    intro a b
    apply LinearMap.ext
    intro x
    funext i
    simp only [act,Matrix.mul_apply,map_sum,map_mul,LinearMap.coe_mk,AddHom.coe_mk,
      LinearMap.sum_apply,Module.End.mul_apply]
    rw [Finset.sum_comm]

theorem unit (i j : ι) (a : R) :
    matrix θ ι (stdBasisMatrix i j a) = Affine.block i j (θ a) := by
  apply LinearMap.ext
  intro x
  funext r
  by_cases h : r = i
  · subst r
    change (∑ s, θ (stdBasisMatrix i j a i s) (x s)) = _
    rw [Finset.sum_eq_single j]
    · simp [Affine.block]
    · intro s _ hs
      simp [stdBasisMatrix,hs.symm]
    · simp
  · simp [matrix,act,Affine.block,stdBasisMatrix,h,Ne.symm h]

theorem scalar (a : R) (x : ι → W) (i : ι) :
    matrix θ ι (Matrix.scalar ι a) x i = θ a (x i) := by
  change (∑ j, θ (Matrix.scalar ι a i j) (x j)) = _
  rw [Finset.sum_eq_single i]
  · simp [Matrix.scalar_apply]
  · intro j _ hj
    simp [Matrix.scalar_apply,hj.symm]
  · simp

def block : (Matrix ι ι R)ˣ →* (Module.End F (ι → W))ˣ :=
  Units.map (matrix θ ι).toMonoidHom

theorem block_root (i : Three) (a : R) :
    (block θ Three (Tag.root (next_ne i) a)).val =
      1 + Affine.block i (BitGame.next i) (θ a) := by
  change matrix θ Three (1 + stdBasisMatrix i (BitGame.next i) a) = _
  rw [map_add,map_one,unit]

theorem block_scalar (a : Rˣ) (x : ι → W) (i : ι) :
    (block θ ι (Units.map (Matrix.scalar ι).toMonoidHom a)).val x i = θ a.val (x i) :=
  scalar θ ι a.val x i

variable {p : ℕ} [Fact p.Prime] {S : Type} [Ring S]
  [Module (ZMod p) R] [Module (ZMod p) S]

theorem smul (φ : R →+* S) (c : ZMod p) (x : R) :
    φ (c • x) = c • φ x := by
  obtain ⟨m,rfl⟩ : ∃ m : ℕ, (m : ZMod p) = c := ⟨c.val,ZMod.natCast_zmod_val c⟩
  rw [Nat.cast_smul_eq_nsmul,Nat.cast_smul_eq_nsmul,map_nsmul]

def linear (p : ℕ) [Fact p.Prime] [Module (ZMod p) R] [Module (ZMod p) S] (φ : R →+* S) :
    R →ₗ[ZMod p] S where
  toFun := φ
  map_add' := map_add φ
  map_smul' := fun c x => smul φ c x

end LinearTest.Hon.MatrixRep
