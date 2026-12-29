import LinearTest.AtomNormalizer
import LinearTest.AtomExtension
import LinearTest.WeightedCorrection

/-!
# Extending a diagonal normalizer by an identity block (P G.1–G.2)

The added block is one further atom.  The approximating diagonal takes
the input sign on that block, so the unnormalized error is unchanged.
-/
noncomputable section
namespace LinearTest.Atom
open Matrix Finset Filter
open scoped Matrix Topology
attribute [local instance] Matrix.frobeniusNormedAddCommGroup

section Finite
variable {A : Type} [Fintype A] [DecidableEq A] (r : A → ℕ) (k : ℕ)

def expandU : U r →* U (extend r k) :=
  Correction.pad (includeOld r k) (includeOld_iso r k)

theorem expandU_dist₂_le [Nonempty (Pt r)] (V W : U r) :
    HS.dist₂ (expandU r k V) (expandU r k W) ≤ HS.dist₂ V W := by
  rw [HS.dist₂, HS.dist₂, expandU, Correction.pad_norm, card_extend]
  refine div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) (Real.sqrt_le_sqrt ?_)
  exact Nat.cast_le.mpr (Nat.le_add_right _ _)

private theorem expand_mul (V : U r) :
    (expandU r k V).val * includeOld r k = includeOld r k * V.val := by
  rw [expandU, Correction.pad_val, Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul,
    Matrix.mul_assoc, includeOld_iso, Matrix.mul_one, Matrix.mul_assoc, includeOld_iso,
    Matrix.mul_one, sub_self, add_zero]

theorem expandU_old (V : U r) (x y : Pt r) :
    (expandU r k V).val (old r k x) (old r k y) = V.val x y := by
  rw [← mul_includeOld r k (expandU r k V).val, expand_mul]
  simp [Matrix.mul_apply, includeOld, (old_injective r k).eq_iff]

theorem expandU_extra_old (V : U r) (x : Fin k) (y : Pt r) :
    (expandU r k V).val (extra r k x) (old r k y) = 0 := by
  rw [← mul_includeOld r k (expandU r k V).val, expand_mul]
  simp [Matrix.mul_apply, includeOld, extra, old]

theorem expandU_extra (V : U r) (x : Pt (extend r k)) (y : Fin k) :
    (expandU r k V).val x (extra r k y) = (1 : Matrix _ _ ℂ) x (extra r k y) := by
  rw [expandU, Correction.pad_val]
  simp [Matrix.mul_apply, includeOld, extra, old]
  rfl

omit [DecidableEq A] in
private theorem sum_extend (f : Pt (extend r k) → ℝ) :
    ∑ i, f i = (∑ x : Pt r, f (old r k x)) + ∑ x : Fin k, f (extra r k x) := by
  rw [← Equiv.sum_comp (equivExtend r k), Fintype.sum_sum_type]
  rfl

theorem expandU_diag (V : U r) (f g : Option A → ℂ) (he : f none = g none) :
    ‖(expandU r k V).val * diagA (extend r k) f - diagA (extend r k) g * (expandU r k V).val‖ =
      ‖V.val * diagA r (f ∘ some) - diagA r (g ∘ some) * V.val‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), HS.sq_entries, HS.sq_entries]
  simp only [sum_extend r k, sub_apply, diagA, mul_diagonal, diagonal_mul, expandU_old,
    expandU_extra_old, expandU_extra, Matrix.one_apply, Function.comp_apply]
  have hne (x : Pt r) (y : Fin k) : old r k x ≠ extra r k y := by simp [old, extra]
  simp only [hne, if_false, zero_mul, mul_zero, sub_self, norm_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero, add_zero]
  have hm (x y : Fin k) : (if extra r k x = extra r k y then (1:ℂ) else 0) *
        f (extra r k y).1 - g (extra r k x).1 *
      (if extra r k x = extra r k y then (1:ℂ) else 0) = 0 := by
    split <;> simp [extra, he]
  simp only [hm, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, sum_const_zero, add_zero]
  rfl

theorem expandU_sign (V : U r) (s : Option A → Bool) (g : A → ℂ) :
    ∃ t : Option A → ℂ,
    ‖(expandU r k V).val * diagA (extend r k) (signs s) * ((expandU r k V)⁻¹).val -
          diagA (extend r k) t‖ =
      ‖V.val * diagA r (signs (s ∘ some)) * (V⁻¹).val - diagA r g‖ := by
  let t : Option A → ℂ := (Option.elim · (signs s none) g)
  refine ⟨t, ?_⟩
  rw [← HS.right (expandU r k V) (_ - diagA (extend r k) t), Matrix.sub_mul,
    Matrix.mul_assoc, show ((expandU r k V)⁻¹).val * (expandU r k V).val = 1 from
      congrArg Subtype.val (inv_mul_cancel (expandU r k V)), Matrix.mul_one,
    ← HS.right V (_ - diagA r g), Matrix.sub_mul, Matrix.mul_assoc,
    show (V⁻¹).val * V.val = 1 from congrArg Subtype.val (inv_mul_cancel V), Matrix.mul_one]
  exact expandU_diag r k V (signs s) t rfl

end Finite

theorem NormalizesSigns.expandU {A : ℕ → Type}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    {r : ∀ i, A i → ℕ} [∀ i, Nonempty (Pt (r i))]
    {l : Filter ℕ} {V : ∀ i, U (r i)} (h : NormalizesSigns l V) (k : ℕ → ℕ) :
    NormalizesSigns l (fun i => Atom.expandU (r i) (k i) (V i)) := by
  intro s
  obtain ⟨g,hg⟩ := h (fun i => s i ∘ some)
  choose t ht using fun i => expandU_sign (r i) (k i) (V i) (s i) (g i)
  refine ⟨t,squeeze_zero (fun i => div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) ?_ hg⟩
  intro i
  rw [ht, card_extend]
  refine div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) (Real.sqrt_le_sqrt ?_)
  exact Nat.cast_le.mpr (Nat.le_add_right _ _)

end LinearTest.Atom
