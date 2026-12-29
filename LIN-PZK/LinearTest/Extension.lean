import LinearTest.Words
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Group.Units.Equiv

/-!
Concrete extension on the direct sum indexed by the finite matrix image,
Proposition 3.1, p. 8. The module can in particular be a complex vector space.
The energy lemmas express preservation of the sum of squared norms when the
given representation preserves squared norm.
-/
namespace LinearTest.Words

variable {I F 𝕜 V : Type*} [Group F] [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]
variable (π : F →* (V ≃ₗ[𝕜] V))

/-- Apply a single linear automorphism on every summand. -/
def copies : (V ≃ₗ[𝕜] V) →* ((F → V) ≃ₗ[𝕜] (F → V)) where
  toFun g :=
    { toFun := fun x t => g (x t)
      invFun := fun x t => g.symm (x t)
      left_inv := by intro x; funext t; exact g.symm_apply_apply _
      right_inv := by intro x; funext t; exact g.apply_symm_apply _
      map_add' := by intro x y; funext t; exact map_add g _ _
      map_smul' := by intro c x; funext t; exact map_smul g c _ }
  map_mul' _ _ := rfl
  map_one' := rfl

/-- Pull back the summand index by left multiplication by the inverse. -/
def regular : F →* ((F → V) ≃ₗ[𝕜] (F → V)) where
  toFun g :=
    { toFun := fun x t => x (g⁻¹ * t)
      invFun := fun x t => x (g * t)
      left_inv := by intro x; funext t; simp
      right_inv := by intro x; funext t; simp
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  map_mul' := by
    intro g h
    apply LinearEquiv.ext
    intro x
    funext t
    change x ((g * h)⁻¹ * t) = x (h⁻¹ * (g⁻¹ * t))
    rw [mul_inv_rev, mul_assoc]
  map_one' := by
    apply LinearEquiv.ext
    intro x
    funext t
    change x ((1 : F)⁻¹ * t) = x t
    rw [inv_one, one_mul]

/-- The controlled action H. -/
def control : (F → V) ≃ₗ[𝕜] (F → V) where
  toFun x t := π t (x t)
  invFun x t := (π t).symm (x t)
  left_inv := by intro x; funext t; exact (π t).symm_apply_apply _
  right_inv := by intro x; funext t; exact (π t).apply_symm_apply _
  map_add' := by intro x y; funext t; exact map_add (π t) _ _
  map_smul' := by intro c x; funext t; exact map_smul (π t) c _

/-- The inversion permutation P. -/
def flipIndex : (F → V) ≃ₗ[𝕜] (F → V) where
  toFun x t := x t⁻¹
  invFun x t := x t⁻¹
  left_inv := by intro x; funext t; simp
  right_inv := by intro x; funext t; simp
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

theorem flip_sq :
    (flipIndex * flipIndex : (F → V) ≃ₗ[𝕜] (F → V)) = 1 := by
  apply LinearEquiv.ext
  intro x
  funext t
  change x t⁻¹⁻¹ = x t
  rw [inv_inv]

theorem flip_control :
    flipIndex * control π * flipIndex = (control π)⁻¹ := by
  apply LinearEquiv.ext
  intro x
  funext t
  change π t⁻¹ (x t⁻¹⁻¹) = (π t)⁻¹ (x t)
  rw [inv_inv, map_inv]

theorem pair :
    let P : (F → V) ≃ₗ[𝕜] (F → V) := flipIndex
    let Q := P * control π
    P * P = 1 ∧ Q * Q = 1 ∧ P * Q = control π := by
  dsimp only
  refine ⟨flip_sq, ?_, ?_⟩
  · rw [← mul_assoc, flip_control, inv_mul_cancel]
  · rw [← mul_assoc, flip_sq, one_mul]

theorem cross (g h : F) :
    copies (π g) * regular h = regular h * copies (π g) := rfl

theorem intertwine (g : F) :
    conj (control π) (regular g) = copies (π g) * regular g := by
  apply LinearEquiv.ext
  intro x
  funext t
  change π t ((π (g⁻¹ * t))⁻¹ (x (g⁻¹ * t))) = π g (x (g⁻¹ * t))
  rw [← LinearEquiv.mul_apply, ← map_inv, ← map_mul,
    mul_inv_rev, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul]

/-- Shared X,Y,Z ports, with the Q-conjugate as intermediate. -/
theorem exact_ports (g : F) (hg : g * g = 1) :
    let Y := copies (F := F) (π g)
    let Z := regular (𝕜 := 𝕜) (V := V) g
    let X := Y * Z
    let P : (F → V) ≃ₗ[𝕜] (F → V) := flipIndex
    let Q := P * control π
    let B := conj Q Z
    Y * Y = 1 ∧ Z * Z = 1 ∧ X * X = 1 ∧ X * Y * Z = 1 ∧
      B * B = 1 ∧ conj P B = X := by
  have hy : copies (F := F) (π g) * copies (π g) = 1 := by
    rw [← map_mul, ← map_mul, hg, map_one, map_one]
  have hz : regular (𝕜 := 𝕜) (V := V) g * regular g = 1 := by
    rw [← map_mul, hg, map_one]
  have hx := conj_sq (control π) _ hz
  rw [intertwine] at hx
  dsimp only
  refine ⟨hy, hz, hx, by rw [mul_assoc _ (copies (π g))]; exact hx, conj_sq _ _ hz, ?_⟩
  rw [← conj_comp, (pair π).2.2, intertwine]

theorem word_map {A B : Type*} [Group A] [Group B]
    (ρ : A →* B) (g : I → A) (w : List I) :
    word (fun i => ρ (g i)) w = ρ (word g w) := by
  induction w with
  | nil => simp [word]
  | cons i w ih => rw [word, word, ih, map_mul]

/-- The hypothesis is the word relation in the actual finite image.
The same choice of P and Q works for every word of any length. -/
theorem extension_chains (g : I → F) (w : List I) (hw : word g w = 1) :
    let P : (F → V) ≃ₗ[𝕜] (F → V) := flipIndex
    let Q := P * control π
    let Z := fun i => regular (𝕜 := 𝕜) (V := V) (g i)
    ∀ C, C = P ∨ C = Q →
      ∃ v : ℕ → ((F → V) ≃ₗ[𝕜] (F → V)),
        v 0 = C ∧ v w.length = C ∧ Chain Z v w ∧ ∀ n, v n * v n = 1 := by
  intro P Q Z C hC
  apply make_chain
  · rcases hC with rfl | rfl
    · exact flip_sq
    · exact (pair π).2.1
  · unfold Z
    rw [word_map, hw, map_one]

section Energy
variable [Fintype F] (q : V → ℝ)

/-- The quadratic weight on a finite direct sum, for q the original
squared norm. The change-of-variables proof works for any weight. -/
noncomputable def energy (x : F → V) : ℝ := ∑ t, q (x t)

theorem preserves_energy (hq : ∀ g v, q (π g v) = q v) (g : F) (x : F → V) :
    energy q (copies (π g) x) = energy q x ∧
    energy q (regular (𝕜 := 𝕜) g x) = energy q x ∧
    energy q (control π x) = energy q x ∧
    energy q (flipIndex (𝕜 := 𝕜) x) = energy q x ∧
    energy q ((flipIndex * control π : (F → V) ≃ₗ[𝕜] (F → V)) x) = energy q x := by
  have hp (u : F → V) : energy q (flipIndex (𝕜 := 𝕜) u) = energy q u :=
    Equiv.sum_comp (Equiv.inv F) (fun t => q (u t))
  have hh : energy q (control π x) = energy q x :=
    Finset.sum_congr rfl (fun t _ => hq t (x t))
  exact ⟨Finset.sum_congr rfl (fun t _ => hq g (x t)),
    Equiv.sum_comp (Equiv.mulLeft g⁻¹) (fun t => q (x t)), hh, hp x, (hp _).trans hh⟩

end Energy
end LinearTest.Words
