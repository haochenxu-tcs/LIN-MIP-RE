import LinearTest.TagBits

/-!
# The bit representation before passing to the chart image

Use A = ℤ for the E §6 model or A = ZMod 2 for P §1.2. The reduction maps
the chart alphabet to its actual permutation image on X.
-/
noncomputable section
namespace LinearTest.Tag.Bits
open Equiv SemidirectProduct LinearTest.Character

variable {G F X D I : Type} [Group G] [Group F] [Fintype D] [DecidableEq D]

def mapCopies {R S : Type} [Ring R] [Ring S] (φ : R →+* S) :
    Copies R D I →* Copies S D I where
  toFun t j := Block.changeRing φ (t j)
  map_one' := by funext j; simp
  map_mul' a b := by funext j; simp

variable (A : Type) [CommRing A]

abbrev Original (A G D I : Type) [CommRing A] [Group G] [Fintype D] [DecidableEq D] :=
  All (MonoidAlgebra.of A G) D I

section Quotient
variable (π : G →* F) [Algebra A (RingOf 2 F)]

def quotient : MonoidAlgebra A G →+* RingOf 2 F :=
  (MonoidAlgebra.lift A G (RingOf 2 F) ((letter 2 F).comp π)).toRingHom

theorem quotient_generator (g : G) :
    quotient A π (MonoidAlgebra.of A G g) = letter 2 F (π g) := by
  exact MonoidAlgebra.lift_of ((letter 2 F).comp π) g

def descend : Original A G D I →* Chart F D I :=
  SemidirectProduct.map (mapCopies (quotient A π)) π (fun g => by
    ext1 t
    funext j
    change Block.changeRing (quotient A π) (Block.scale (MonoidAlgebra.of A G g⁻¹) (t j)) =
      Block.scale (letter 2 F (π g)⁻¹) (Block.changeRing (quotient A π) (t j))
    rw [Block.change_scale,quotient_generator,map_inv])

theorem descend_outer (g : G) :
    descend (D := D) (I := I) A π (inr g) = inr (π g) := by
  rw [descend,SemidirectProduct.map_inr]

variable [DecidableEq I]

def originalMark (G D : Type) [Group G] [Fintype D] [DecidableEq D] (j : I) :
    Copies (MonoidAlgebra A G) D I := Pi.mulSingle j (Block.center 1)

theorem descend_mark (j : I) :
    descend (D := D) A π (inl (originalMark A G D j)) = inl (z j) := by
  rw [descend,SemidirectProduct.map_inl]
  congr 1
  funext i
  by_cases h : i = j
  · subst i
    simp [z,mapCopies,originalMark,Block.change_center]
  · simp [z,mapCopies,originalMark,h]

def originalPort (g : G) (j : I) : Original A G D I :=
  inr g * inl (originalMark A G D j) * inr g⁻¹

theorem descend_port (g : G) (j : I) :
    descend (D := D) A π (originalPort A g j) = port (π g) j := by
  rw [originalPort,map_mul,map_mul,descend_outer,descend_outer,descend_mark,map_inv,port]

end Quotient

variable (K : Type) [Field K] (ρ : G →* Perm X) (b : I → X → Bool) [Fintype I]
    [Algebra A (RingOf 2 ρ.range)]

def realize : Original A G D I →* Module.End K (Sample ρ.range D X I → K) :=
  (rep K ρ.range.subtype b).comp (descend A ρ.rangeRestrict)

theorem realize_fixed (g : G) :
    realize A K ρ b (inr g : Original A G D I) (fun _ => 1) = fun _ => 1 := by
  rw [realize, MonoidHom.comp_apply,descend_outer,fixed]

variable [DecidableEq I]

theorem realize_translated (g : G) (j : I) (v : Sample ρ.range D X I → K)
    (x : Sample ρ.range D X I) :
    realize A K ρ b (originalPort A g j) v x = sign K (b j (ρ g⁻¹ x.1)) * v x := by
  rw [realize,MonoidHom.comp_apply,descend_port,translated,← map_inv ρ.rangeRestrict]
  rfl

theorem realize_forbidden (q : List (G × I × Bool))
    (hx : ∀ x : X, ∃ a ∈ q, a.2.2 ≠ b a.2.1 (ρ a.1⁻¹ x)) :
    mask (realize A K ρ b) (q.map fun a => (originalPort (D := D) A a.1 a.2.1,a.2.2)) = 0 := by
  ext v x
  simp only [LinearMap.zero_apply,Pi.zero_apply]
  specialize hx x.1
  induction q generalizing v with
  | nil => simp at hx
  | cons a q ih =>
    simp only [List.map_cons,mask_cons,Pi.smul_apply,Pi.add_apply,smul_eq_mul,realize_translated]
    obtain ⟨c,hc,hbad⟩ := hx
    rcases List.mem_cons.mp hc with h | h
    · subst c
      rw [Affine.cancel_sign K _ _ hbad, mul_zero]
    · rw [ih v ⟨c,h,hbad⟩]
      simp

omit [Fintype D] [DecidableEq D] [DecidableEq I] in
theorem finite_sample [Finite X] [Finite D] : Finite (Sample ρ.range D X I) := by
  classical
  letI := Fintype.ofFinite X
  letI : Finite (RingOf 2 ρ.range) :=
    Finite.of_equiv (ρ.range → ZMod 2) Finsupp.equivFunOnFinite.symm
  unfold Sample Row
  infer_instance

end LinearTest.Tag.Bits
