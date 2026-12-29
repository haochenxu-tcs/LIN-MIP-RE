import Advance.BlockFinal
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-! # Spectral norm estimates for self-adjoint rectangular restrictions -/
noncomputable section
namespace LinearTest.Internal.Improvement
open Matrix Finset Cheeger Center
open scoped Matrix ComplexOrder
attribute [local instance] Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace
variable {n J I : Type} [Fintype n] [DecidableEq n] [Fintype J] [Nonempty J]
  [Fintype I] {P Q R V X Y Z A W : Matrix n n ℂ}
  {F : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} {ρ μ : ℝ}


open Adjoint
open scoped InnerProductSpace

theorem spectrum_small {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [FiniteDimensional ℂ G] {T : G →ₗ[ℂ] G} (h : T.IsSymmetric)
    (hρ : 0 ≤ ρ)
    (he : ∀ (x : G) (a : ℝ), x ≠ 0 → T x = (a : ℂ) • x → |a| ≤ ρ) (x : G) :
    ‖T x‖ ≤ ρ * ‖x‖ := by
  let d := Module.finrank ℂ G
  let B := h.eigenvectorBasis (n:=d) rfl
  have hh (i : Fin d) : |h.eigenvalues (n:=d) rfl i| ≤ ρ :=
    he (B i) _ (B.toBasis.ne_zero i) (h.apply_eigenvectorBasis rfl i)
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [← B.repr.norm_map (T x),← B.repr.norm_map x,mul_pow,PiLp.norm_sq_eq_of_L2,
    PiLp.norm_sq_eq_of_L2,Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  unfold B
  rw [h.eigenvectorBasis_apply_self_apply,norm_mul,RCLike.norm_ofReal,
    mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (abs_nonneg _) (hh i) _) (sq_nonneg _)

def lineSpace (P Q V : Matrix n n ℂ) : Submodule ℂ (EuclideanSpace ℂ (n × n)) where
  carrier := {x | P * mat x = mat x ∧ mat x * Q = mat x ∧ (Vᴴ * mat x).trace=0}
  zero_mem' := by
    change P*0=(0:Matrix n n ℂ) ∧ (0:Matrix n n ℂ)*Q=0 ∧ (Vᴴ * 0).trace=0
    simp
  add_mem' := by
    rintro x y ⟨hx,hy,hz⟩ ⟨hx',hy',hz'⟩
    change P*(mat x+mat y) = _ ∧ (mat x+mat y)*Q = _ ∧ (Vᴴ*(mat x+mat y)).trace=0
    rw [Matrix.mul_add,hx,hx',Matrix.add_mul,hy,hy',Matrix.mul_add,trace_add,hz,hz',add_zero]
    exact ⟨rfl,rfl,rfl⟩
  smul_mem' := by
    rintro c x ⟨hx,hy,hz⟩
    change P*(c • mat x) = _ ∧ (c • mat x)*Q = _ ∧ (Vᴴ*(c • mat x)).trace=0
    rw [Matrix.mul_smul,hx,Matrix.smul_mul,hy,Matrix.mul_smul,trace_smul,hz,smul_zero]
    exact ⟨rfl,rfl,rfl⟩

def vectorMap (F : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) :
    EuclideanSpace ℂ (n × n) →ₗ[ℂ] EuclideanSpace ℂ (n × n) where
  toFun x := vec (F (mat x))
  map_add' x y := by change vec (F (mat x+mat y))=_;rw [map_add]; rfl
  map_smul' c x := by change vec (F (c • mat x))=_;rw [map_smul]; rfl

theorem subspace_spectrum_small {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [FiniteDimensional ℂ G] {T : G →ₗ[ℂ] G} (h : T.IsSymmetric)
    (S : Submodule ℂ G) (hS : ∀ x ∈ S, T x ∈ S)
    (hρ : 0 ≤ ρ)
    (he : ∀ x ∈ S, ∀ a : ℝ, x ≠ 0 → T x = (a : ℂ) • x → |a| ≤ ρ)
    (x : G) (hx : x ∈ S) : ‖T x‖ ≤ ρ * ‖x‖ := by
  have hT := h.restrict_invariant hS
  have hh (y : S) (a : ℝ) (hy : y ≠ 0) (ha : T.restrict hS y = (a:ℂ) • y) :
      |a| ≤ ρ := by
    apply he y.val y.property a
    · exact fun h0 => hy (Subtype.ext h0)
    · exact congrArg Subtype.val ha
  exact spectrum_small hT hρ hh (⟨x,hx⟩ : S)

theorem vectorMap_symmetric (hf : Channel F) : (vectorMap F).IsSymmetric := by
  intro x y
  change ⟪vec (F (mat x)), y⟫_ℂ = ⟪x,vec (F (mat y))⟫_ℂ
  have h1 := hf.adjoint (mat x) (mat y)
  rw [← inner_vec,← inner_vec,vec_mat,vec_mat] at h1
  exact h1.symm

theorem restricted_small (hf : Channel F)
    (hb : ∀ A, F (P*A*Q)=P*F A*Q) (hp : Projection P)
    (he : F V=μ • V) (hρ : 0 ≤ ρ)
    (hsmall : ∀ (Y : Matrix n n ℂ) (a : ℝ),
      P*Y=Y → Y*Q=Y → (Vᴴ*Y).trace=0 → Y ≠ 0 → F Y=a • Y → |a| ≤ ρ)
    (hl : P*X=X) (hr : X*Q=X) (ho : (Vᴴ*X).trace=0) :
    ‖F X‖ ≤ ρ * ‖X‖ := by
  let S := lineSpace P Q V
  have hs : ∀ x ∈ S, vectorMap F x ∈ S := by
    rintro x ⟨h1,h2,h3⟩
    change P * F (mat x) = _ ∧ F (mat x)*Q = _ ∧ (Vᴴ*F (mat x)).trace=0
    have hh := hb (mat x)
    rw [h1,h2] at hh
    have hL : P * F (mat x)=F (mat x) := by
      conv_lhs => rw [hh,← Matrix.mul_assoc,← Matrix.mul_assoc,hp.square]
      exact hh.symm
    rw [hL] at hh
    exact ⟨hL,hh.symm,by rw [hf.adjoint,he,conjTranspose_smul,Matrix.smul_mul,
      trace_smul,h3,smul_zero]⟩
  have hh (x : EuclideanSpace ℂ (n × n)) (hx : x ∈ S) (a : ℝ)
      (hn : x ≠ 0) (ha : vectorMap F x=(a:ℂ) • x) : |a| ≤ ρ := by
    obtain ⟨h1,h2,h3⟩ := hx
    apply hsmall (mat x) a h1 h2 h3
    · intro hz
      apply hn
      rw [← vec_mat x,hz]
      rfl
    · rw [← Complex.coe_smul]
      exact congrArg mat ha
  have h := subspace_spectrum_small (vectorMap_symmetric hf) S hs hρ hh
    (vec X) ⟨hl,hr,ho⟩
  change ‖vec (F X)‖ ≤ ρ*‖vec X‖ at h
  rwa [norm_vec,norm_vec] at h

end LinearTest.Internal.Improvement
