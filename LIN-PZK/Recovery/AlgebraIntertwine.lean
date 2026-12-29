import Recovery.AlgebraDiagonal
import Recovery.AlgebraLipschitz

/-! # Equivariant range editing by a single finite diagonal reweighting

The resulting isometry works simultaneously for every pair of unitaries
whose target unitary preserves the prescribed blocks. -/
noncomputable section
namespace LinearTest.Internal.Improvement
open Matrix Finset
open scoped Matrix ComplexOrder
attribute [local instance] Matrix.frobeniusNormedAddCommGroup

variable {I n m : Type} [Fintype I] [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  {b : ℕ} {X Y A : Matrix n m ℂ} {P : Matrix n n ℂ}

theorem Stretch.range_eq (ha : Stretch A X) (hp : Projection P)
    (h : P*A=A) (hz : ∃ Z : Matrix m n ℂ, A*Z=P)
    (hh : ∃ H : Matrix m m ℂ, X=A*H) : X*Xᴴ=P := by
  obtain ⟨Z,hz⟩ := hz
  obtain ⟨H,hh⟩ := hh
  have hx : P*X=X := by rw [hh,← Matrix.mul_assoc,h]
  have hl : P*(X*Xᴴ)=X*Xᴴ := by rw [← Matrix.mul_assoc,hx]
  have hr : X*Xᴴ*A=A := by
    obtain ⟨D,_,_,hA⟩ := ha.expand
    rw [hA,Matrix.mul_add,← Matrix.mul_assoc (X*Xᴴ) X,partial_right ha.initial]
  have hf : X*Xᴴ*P=P := by rw [← hz,← Matrix.mul_assoc,hr]
  have hg := congrArg conjTranspose hl
  rw [conjTranspose_mul,(range_proj ha.initial).herm,hp.herm,hf] at hg
  exact hg.symm

theorem perturb_intertwiner (u : unitaryGroup m ℂ) (v : unitaryGroup n ℂ)
    (X Y : Matrix n m ℂ) :
    ‖v.val*Y-Y*u.val‖^2 ≤ 2 * ‖v.val*X-X*u.val‖^2 + 8 * ‖Y-X‖^2 := by
  have h : ‖v.val*Y-Y*u.val‖ ≤ ‖v.val*X-X*u.val‖ + 2 * ‖Y-X‖ := by
    rw [show v.val*Y-Y*u.val = v.val*X-X*u.val + (v.val*(Y-X)-(Y-X)*u.val) by
      rw [Matrix.mul_sub,Matrix.sub_mul];abel]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    refine (norm_sub_le _ _).trans ?_
    rw [HS.left,HS.right,two_mul]
  linarith only [pow_le_pow_left₀ (norm_nonneg _) h 2,
    sq_nonneg (‖v.val*X-X*u.val‖ - 2 * ‖Y-X‖)]

theorem tilted_polar (E : I → Matrix n n ℂ) (he : ∀ i, Projection (E i))
    (ho : ∀ i j, i ≠ j → E i * E j = 0) (hu : ∑ i, E i = 1)
    (a : I → Fin (b+1)) (hy : Projection (Yᴴ*Y))
    (hp : Projection P) (h : P*(tilt E a*Y)=tilt E a*Y)
    (hz : ∃ Z : Matrix m n ℂ, tilt E a * Y * Z=P) :
    ∃ X : Matrix n m ℂ, Xᴴ*X=Yᴴ*Y ∧ X*Xᴴ=P ∧
      ∀ (u : unitaryGroup m ℂ) (v : unitaryGroup n ℂ), (∀ i, Commute v.val (E i)) →
      ‖v.val*X-X*u.val‖^2 ≤ 4^b * ‖v.val*Y-Y*u.val‖^2 := by
  have ha : (tilt E a*Y) * (Yᴴ*Y) = tilt E a*Y := by rw [Matrix.mul_assoc,partial_eq hy]
  have ht : ((tilt E a*Y)ᴴ*(tilt E a*Y) - Yᴴ*Y).PosSemidef := by
    have ht := (tilt_bounds E he ho hu a).1.conjTranspose_mul_mul_same Y
    rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul] at ht
    simpa only [conjTranspose_mul,Matrix.mul_assoc] using ht
  obtain ⟨X,hx,hp',hh⟩ := polar_expansion hy ha ht
  refine ⟨X,hx,hp'.range_eq hp h hz hh,fun u v hv => ?_⟩
  refine (hp'.intertwine v u).trans ?_
  rw [← Matrix.mul_assoc,(tilt_commute E a hv).eq,Matrix.mul_assoc,
    Matrix.mul_assoc (tilt E a) Y,← Matrix.mul_sub]
  exact tilt_norm E he ho hu a _

theorem reweight [DecidableEq I] (E : I → Matrix n n ℂ) (he : ∀ i, Projection (E i))
    (ho : ∀ i j, i ≠ j → E i * E j = 0) (hu : ∑ i, E i = 1)
    (hy : Projection (Yᴴ*Y)) (b : ℕ) :
    ∃ Z : Matrix n m ℂ, Zᴴ*Z=Yᴴ*Y ∧ (∀ i, Commute (Z*Zᴴ) (E i)) ∧
      ∀ (u : unitaryGroup m ℂ) (v : unitaryGroup n ℂ), (∀ i, Commute v.val (E i)) →
      3 * ((b:ℝ)+1) * (‖v.val*Z-Z*u.val‖^2 - 2*4^b * ‖v.val*Y-Y*u.val‖^2)
        ≤ 224 * Fintype.card n := by
  obtain ⟨a,P,Q,hp,h,hz,hq,hr,hc,hb⟩ := tilted_repair E he ho hu Y b
  obtain ⟨X,hx,hp',hw⟩ := tilted_polar E he ho hu a hy hp h hz
  obtain ⟨Z,h1,h2,h3⟩ := replace_range hp hq hr.symm hp'
  refine ⟨Z,h1.trans hx,fun i => h2.symm ▸ hc i,fun u v hv => ?_⟩
  have ht : ‖v.val*Z-Z*u.val‖^2 - 2*4^b * ‖v.val*Y-Y*u.val‖^2 ≤
      8 * ‖P-Q‖^2 := by linarith only [h3,hw u v hv,perturb_intertwiner u v X Z]
  linarith only [hb,mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 3 * ((b:ℝ)+1))]

end LinearTest.Internal.Improvement
