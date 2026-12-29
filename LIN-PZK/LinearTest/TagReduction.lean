import LinearTest.TagPolynomial

/-!
# Reduction of a parabolic tag to the finite permutation image

The external group need not be finite. The homomorphism used for the
honest phase model reduces coefficients and the chart image at once.
-/
noncomputable section
namespace LinearTest.Tag
open Equiv SemidirectProduct

variable {R S D : Type} [Ring R] [Ring S] [Fintype D] [DecidableEq D]

namespace Block

def changeRing (φ : R →+* S) : Block R D →* Block S D where
  toFun t := ⟨φ ∘ t.a, Units.map (φ.mapMatrix.toMonoidHom) t.s, φ ∘ t.b, φ t.z⟩
  map_one' := by
    change (⟨φ ∘ (0 : D → R),Units.map φ.mapMatrix.toMonoidHom 1,
      φ ∘ (0 : D → R),φ 0⟩ : Block S D) = ⟨0,1,0,0⟩
    simp [Function.comp_def]
    rfl
  map_mul' := by
    intro t v
    rw [product, product]
    apply Block.ext
    · funext i
      simp only [Function.comp_apply,Pi.add_apply,map_add,φ.map_vecMul]
      rfl
    · exact map_mul _ _ _
    · funext i
      simp only [Function.comp_apply,Pi.add_apply,map_add,φ.map_mulVec]
      rfl
    · simp [map_add,φ.map_dotProduct]

theorem change_center (φ : R →+* S) (z : R) :
    changeRing (D := D) φ (center z) = center (φ z) := by
  simp [changeRing,center, Function.comp_def]
  rfl

theorem change_scale (φ : R →+* S) (x : R) (t : Block R D) :
    changeRing φ (scale x t) = scale (φ x) (changeRing φ t) := by
  simp [changeRing,scale,Function.comp_def]

end Block

variable {G F X : Type} [Group G] [Group F] {p : ℕ}

def reduce (p : ℕ) (π : G →* F) : MonoidAlgebra ℤ G →+* RingOf p F :=
  (MonoidAlgebra.lift ℤ G (RingOf p F) ((letter p F).comp π)).toRingHom

theorem reduce_generator (π : G →* F) (g : G) :
    reduce p π (MonoidAlgebra.of ℤ G g) = letter p F (π g) := by
  exact MonoidAlgebra.lift_of ((letter p F).comp π) g

abbrev Integral (G D : Type) [Group G] [Fintype D] [DecidableEq D] :=
  SemidirectProduct (Block (MonoidAlgebra ℤ G) D) G (Block.action (MonoidAlgebra.of ℤ G))

def reduceJoint (p : ℕ) (π : G →* F) : Integral G D →* Joint p F D :=
  SemidirectProduct.map (Block.changeRing (reduce p π)) π (fun g => by
    ext1 t
    change Block.changeRing (reduce p π) (Block.scale (MonoidAlgebra.of ℤ G g⁻¹) t) =
      Block.scale (letter p F (π g)⁻¹) (Block.changeRing (reduce p π) t)
    rw [Block.change_scale,reduce_generator,map_inv])

variable (ρ : G →* Perm X) (f : X → ZMod p)

abbrev Model (p : ℕ) (D : Type) := Space p ρ.range D X

def realize : Integral G D →* Perm (Model ρ p D) :=
  (joint ρ.range.subtype f).comp (reduceJoint p ρ.rangeRestrict)

def mark (G D : Type) [Group G] [Fintype D] [DecidableEq D] : Integral G D :=
  inl (Block.center 1)

theorem realize_mark :
    realize (D := D) ρ f (mark G D) = phase f := by
  rw [realize, MonoidHom.comp_apply, mark, reduceJoint, SemidirectProduct.map_inl,
    Block.change_center,map_one,joint_mark]

theorem realize_external (g : G) :
    realize (D := D) ρ f (inr g) = extAction ρ.range.subtype p D (ρ.rangeRestrict g) := by
  rw [realize, MonoidHom.comp_apply, reduceJoint, SemidirectProduct.map_inr, joint_external]

theorem realize_order [Fact p.Prime] (hf : f ≠ 0) :
    orderOf (realize (D := D) ρ f (mark G D)) = p := by
  rw [realize_mark, phase_order f hf]

omit [Fintype D] [DecidableEq D] in
theorem finite_model [Finite X] [Finite D] [NeZero p] : Finite (Model ρ p D) := by
  classical
  letI := Fintype.ofFinite X
  exact finite_space

theorem realize_polynomial [NeZero p] (l : List (G × ZMod p)) :
    realize (D := D) ρ f (polynomial inr (mark G D) l) =
      phase (eval ρ f l) := by
  induction l with
  | nil =>
    change realize _ _ 1 = _
    rw [map_one]
    exact phase_zero.symm
  | cons a l ih =>
    change realize ρ f ((inr a.1 * mark G D ^ a.2.val * (inr a.1)⁻¹) *
      polynomial inr (mark G D) l) = _
    rw [map_mul,ih,map_mul,map_mul,map_pow,map_inv,realize_mark,realize_external,
      phase_pow_conj,phase_mul]
    simp only [← map_inv ρ.rangeRestrict]
    rfl

theorem realize_iff [NeZero p] (D : Type) [Fintype D] [DecidableEq D]
    (l : List (G × ZMod p)) :
    realize (D := D) ρ f (polynomial inr (mark G D) l) = 1 ↔ eval ρ f l = 0 := by
  rw [realize_polynomial,phase_iff]

end LinearTest.Tag
