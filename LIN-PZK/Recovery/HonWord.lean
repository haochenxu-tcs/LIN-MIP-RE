import Recovery.HonTorus
import Recovery.HonCyclic
import Recovery.HonCrossed

/-! # Transporting the root presentation to the outer matrices

Every positive or inverse chart generator gives a conjugation word
inside the three cyclic root groups. A second family of words realizes
the bits in these same generators.
-/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000
namespace LinearTest.Hon.Generate
open Draw Test Words BitGame SemidirectProduct ChartsRecovery Panel Lift Matrix
open scoped Classical Matrix

variable {r p : ℕ} [Fact p.Prime] {J : Type} [Fintype J]

def includeTags (r : ℕ) (J : Type) : T r J →* Tags (ChartGroup r) J :=
  inl.comp {
    toFun := fun t j => (t j).val
    map_one' := rfl
    map_mul' := by intros; rfl }

def mark (r : ℕ) (j : J) : T r J :=
  fun k => ⟨Tag.Bits.originalMark (ZMod 2) (ChartGroup r) Three j k,by
    rw [Tag.Bits.originalMark,Pi.mulSingle_apply]
    split
    · exact Tag.Block.center_mem _ _
    · exact (Tag.J _ _).one_mem⟩

theorem mark_square (r : ℕ) (j : J) : mark r j * mark r j = 1 := by
  have h : (1 : MonoidAlgebra (ZMod 2) (ChartGroup r)) + 1 = 0 := by
    have he : (1 : ZMod 2) + 1 = 0 := by decide
    simpa using congrArg (algebraMap (ZMod 2) (MonoidAlgebra (ZMod 2) (ChartGroup r))) he
  funext k
  apply Subtype.ext
  change Tag.Bits.originalMark (ZMod 2) (ChartGroup r) Three j k *
    Tag.Bits.originalMark (ZMod 2) (ChartGroup r) Three j k = 1
  rw [Tag.Bits.originalMark,Pi.mulSingle_apply]
  split
  · rw [Tag.Block.center_mul,h]; rfl
  · exact one_mul _

theorem mark_central (r : ℕ) (j : J) (t : T r J) : Commute (mark r j) t := by
  change _ * _ = _ * _
  funext k
  apply Subtype.ext
  change Tag.Bits.originalMark (ZMod 2) (ChartGroup r) Three j k * (t k).val =
    (t k).val * Tag.Bits.originalMark (ZMod 2) (ChartGroup r) Three j k
  rw [Tag.Bits.originalMark,Pi.mulSingle_apply]
  split
  · exact Tag.Block.central _ _
  · rw [one_mul,mul_one]

def embed (r p : ℕ) (J : Type) : MonoidAlgebra (ZMod p) (T r J) →+* BaseRing r p J :=
  (MonoidAlgebra.lift (ZMod p) _ _ ((MonoidAlgebra.of (ZMod p) _).comp
    (includeTags r J))).toRingHom

theorem embed_of (t : T r J) :
    embed r p J (MonoidAlgebra.of (ZMod p) _ t) =
      MonoidAlgebra.of (ZMod p) _ (includeTags r J t) :=
  MonoidAlgebra.lift_of _ t

def directionMap (r p : ℕ) [Fact p.Prime] (J : Type) [Fintype J] :
    Space r p J →ₗ[ZMod p] TwoRing r p J :=
  (MatrixRep.linear p (embed r p J).mapMatrix).comp (coeffMap r p J)

def extend (r p : ℕ) (J : Type) :
    (Matrix Three Three (Body r p J))ˣ →* OuterGroup r p J :=
  Units.map (embed r p J).mapMatrix.mapMatrix.toMonoidHom

abbrev Source (r p : ℕ) (J : Type) := Three × Space r p J

def rootOf (z : Source r p J) : Outer r J (Coeff p (Space r p J)) :=
  .inr (.inr (.inl (z.1,z.2,z.2 none)))

theorem rootOf_eval (z : Source r p J) :
    group (directionMap r p J) (rootOf z) = extend r p J (letter r p J z) := by
  unfold extend letter rootOf
  rw [group,Tag.map_root]
  unfold coeff
  split
  · rfl
  · rw [MatrixRep.smul,map_one]

theorem expression {u : (Matrix Three Three (Body r p J))ˣ}
    (hu : u ∈ Tag.EL (Body r p J) Three) :
    ∃ w : W (Source r p J),
      word (Atom.orient (group (directionMap r p J))) (rename rootOf w) =
        extend r p J u := by
  rw [← generates] at hu
  have hs : ∃ w : W (Source r p J), word (Atom.orient (letter r p J)) w = u := by
    induction hu using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨a,rfl⟩ := hx
      exact ⟨[(a,true)],by rw [word,word,mul_one]; rfl⟩
    | one => exact ⟨[],rfl⟩
    | mul x y _ _ hx hy =>
      obtain ⟨a,rfl⟩ := hx
      obtain ⟨b,rfl⟩ := hy
      exact ⟨a++b,MarkerWord.append _ _ _⟩
    | inv x _ hx =>
      obtain ⟨a,rfl⟩ := hx
      exact ⟨Test.inv a,inv_eval _ _⟩
  obtain ⟨w,hw⟩ := hs
  refine ⟨w,?_⟩
  rw [rename_eval]
  simp only [rootOf_eval]
  rw [word_hom,hw]

theorem bit_expression (r p : ℕ) [Fact p.Prime] (j : J) :
    ∃ w : W (Source r p J),
      word (Atom.orient (group (directionMap r p J))) (rename rootOf w) =
        group (directionMap r p J) (.inr (.inl j)) := by
  let x := MonoidAlgebra.of (ZMod p) (T r J) (mark r j)
  have hx : x*x = 1 := by unfold x; rw [← map_mul,mark_square,map_one]
  obtain ⟨u,hu,he⟩ := Torus.scalar_mem x hx
  obtain ⟨w,hw⟩ := expression hu
  refine ⟨w,hw.trans ?_⟩
  apply Units.ext
  change (embed r p J).mapMatrix.mapMatrix u.val =
    Matrix.scalar Three (Matrix.scalar Two (MonoidAlgebra.of (ZMod p) _ (includeTags r J (mark r j))))
  rw [he,← embed_of]
  ext i l a b
  by_cases hi : i = l <;> by_cases ha : a = b <;>
    simp [RingHom.mapMatrix_apply,Matrix.scalar,Matrix.diagonal,hi,ha,x]

end LinearTest.Hon.Generate
