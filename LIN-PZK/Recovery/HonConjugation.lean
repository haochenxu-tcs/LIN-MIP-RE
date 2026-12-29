import Recovery.HonWord

/-! # Concrete outer conjugations

Transport the chart automorphism to the three roots. The equality
is proved inside the crossed product, before any period or finite
table is given.
-/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000
namespace LinearTest.Hon.Generate
open Draw Test Words BitGame SemidirectProduct ChartsRecovery Panel Lift Matrix
open scoped Classical Matrix

variable {r p : ℕ} [Fact p.Prime] {J : Type} [Fintype J]

def twist (J : Type) (g : ChartGroup r) : T r J →* T r J where
  toFun t j := ⟨Tag.Block.action (MonoidAlgebra.of (ZMod 2) _) g (t j).val,
    (t j).property⟩
  map_one' := by
    funext j
    apply Subtype.ext
    exact map_one (Tag.Block.action (D := Three) (MonoidAlgebra.of (ZMod 2) (ChartGroup r)) g)
  map_mul' t v := by
    funext j
    apply Subtype.ext
    exact map_mul (Tag.Block.action (D := Three) (MonoidAlgebra.of (ZMod 2) (ChartGroup r)) g) _ _

theorem twist_eq (g : ChartGroup r) (t : T r J) :
    inr g * includeTags r J t = includeTags r J (twist J g t) * inr g := by
  apply SemidirectProduct.ext
  · change (1 * Tag.Bits.actionPi (MonoidAlgebra.of (ZMod 2) (ChartGroup r)) g
      (fun j => (t j).val)) =
      (fun j => (twist J g t j).val) * Tag.Bits.actionPi
        (MonoidAlgebra.of (ZMod 2) (ChartGroup r)) 1 1
    rw [one_mul,map_one,mul_one]
    rfl
  · change g * 1 = 1 * g
    rw [one_mul,mul_one]

def action (p : ℕ) (J : Type) (g : ChartGroup r) :
    MonoidAlgebra (ZMod p) (T r J) →+* MonoidAlgebra (ZMod p) (T r J) :=
  (MonoidAlgebra.lift (ZMod p) _ _ ((MonoidAlgebra.of (ZMod p) _).comp
    (twist J g))).toRingHom

theorem action_of (g : ChartGroup r) (t : T r J) : action p J g (MonoidAlgebra.of (ZMod p) _ t) =
    MonoidAlgebra.of (ZMod p) _ (twist J g t) :=
  MonoidAlgebra.lift_of _ t

theorem covariance (g : ChartGroup r) (x : MonoidAlgebra (ZMod p) (T r J)) :
    MonoidAlgebra.of (ZMod p) _ (inr g) * embed r p J x =
      embed r p J (action p J g x) * MonoidAlgebra.of (ZMod p) _ (inr g) := by
  induction x using MonoidAlgebra.induction_on with
  | hM t => rw [action_of,embed_of,embed_of,← map_mul,← map_mul,twist_eq]
  | hadd x y hx hy => rw [map_add,map_add,map_add,mul_add,add_mul,hx,hy]
  | hsmul k x hx =>
    obtain ⟨m,rfl⟩ : ∃ m : ℕ, (m : ZMod p) = k := ⟨k.val,ZMod.natCast_zmod_val k⟩
    rw [Nat.cast_smul_eq_nsmul,map_nsmul,map_nsmul,map_nsmul,mul_smul_comm,smul_mul_assoc,hx]

theorem matrix_covariance {R S : Type} [Ring R] [Ring S] (I : Type)
    [Fintype I] [DecidableEq I] (d : S) (φ : R →+* S) (α : R →+* R)
    (h : ∀ x, d * φ x = φ (α x) * d) (x : Matrix I I R) :
    Matrix.scalar I d * φ.mapMatrix x = φ.mapMatrix (α.mapMatrix x) * Matrix.scalar I d := by
  ext i j
  simp [Matrix.scalar,Matrix.diagonal_mul,Matrix.mul_diagonal,RingHom.mapMatrix_apply,h]

def chart (p : ℕ) (J : Type) (g : ChartGroup r) :=
  diagonal r p J (inr g)

theorem chart_covariance (g : ChartGroup r) (x : (Matrix Three Three (Body r p J))ˣ) :
    chart p J g * extend r p J x = extend r p J
      (Units.map (action p J g).mapMatrix.mapMatrix.toMonoidHom x) * chart p J g := by
  apply Units.ext
  exact matrix_covariance Three _ _ _
    (matrix_covariance Two _ _ _ (covariance g)) x.val

def baseCoeff (a : Three) (h : Coeff p (Space r p J)) : Body r p J :=
  if a = 0 then coeffMap r p J h.1 else h.2 • (1 : Body r p J)

def outerRoot (a : Three) (h : Coeff p (Space r p J)) : Outer r J (Coeff p (Space r p J)) :=
  .inr (.inr (.inl (a,h)))

theorem outerRoot_eq (a : Three) (h : Coeff p (Space r p J)) :
    group (directionMap r p J) (outerRoot a h) =
      extend r p J (Tag.root (next_ne a) (baseCoeff a h)) := by
  unfold extend outerRoot
  rw [group,Tag.map_root]
  unfold coeff baseCoeff
  split
  · rfl
  · rw [MatrixRep.smul,map_one]

theorem chart_expression (g : ChartGroup r) (a : Three) (h : Coeff p (Space r p J)) :
    ∃ w : W (Source r p J),
      word (Atom.orient (group (directionMap r p J))) (rename rootOf w) =
        chart p J g * group (directionMap r p J) (outerRoot a h) * (chart p J g)⁻¹ := by
  rw [outerRoot_eq,chart_covariance,mul_inv_cancel_right,Tag.map_root]
  exact expression (Tag.root_mem _ _)

end LinearTest.Hon.Generate
