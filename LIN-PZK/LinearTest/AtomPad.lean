import LinearTest.AtomExtension
import LinearTest.AtomPhase
import LinearTest.AtomFamily
import LinearTest.WeightedCorrection

/-!
# Extension of center signs and cyclic colors (P §2.3, G.1–G.2)

The entire added space is one more atom. Its sign is unconstrained on
input and copied exactly on output. Estimates on the original atoms
therefore pay no error for padding by the identity.
-/

noncomputable section
namespace LinearTest.Atom
open Matrix
open scoped Matrix
attribute [local instance] Matrix.frobeniusNormedAddCommGroup

variable {A : Type} [Fintype A] [DecidableEq A] {r : A → ℕ} {k : ℕ}

def padOld (r : A → ℕ) (k : ℕ) : U r →* U (extend r k) :=
  Correction.pad (includeOld r k) (includeOld_iso r k)

theorem padOld_val (V : U r) (k : ℕ) :
    (padOld r k V).val =
      includeOld r k * V.val * (includeOld r k)ᴴ + (1 - includeOld r k * (includeOld r k)ᴴ) := rfl

theorem diag_includeOld (r : A → ℕ) (k : ℕ) (f : Option A → ℂ) :
    diagA (extend r k) f * includeOld r k = includeOld r k * diagA r (f ∘ some) := by
  ext i j
  rw [diagA,diagA,diagonal_mul,mul_diagonal]
  by_cases h : i = old r k j
  · subst i
    simp [includeOld,old]
  · simp [includeOld,h]

theorem includeOld_diag (r : A → ℕ) (k : ℕ) (f : Option A → ℂ) :
    (includeOld r k)ᴴ * diagA (extend r k) f = diagA r (f ∘ some) * (includeOld r k)ᴴ := by
  ext i j
  rw [diagA,diagA,diagonal_mul,mul_diagonal,conjTranspose_apply]
  by_cases h : j = old r k i
  · subst j
    simp [includeOld,old]
  · simp [includeOld,h]

private theorem comp_diag (r : A → ℕ) (k : ℕ) (f : Option A → ℂ) :
    (1 - includeOld r k * (includeOld r k)ᴴ) * diagA (extend r k) f =
      f none • (1 - includeOld r k * (includeOld r k)ᴴ) := by
  let P := 1 - includeOld r k * (includeOld r k)ᴴ
  have hp : P * includeOld r k = 0 := by
    unfold P
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,includeOld_iso,
      Matrix.mul_one,sub_self]
  ext i ⟨_|a,j⟩
  · rw [diagA,mul_diagonal,smul_apply,smul_eq_mul,mul_comm]
  · have h : P i (old r k ⟨a,j⟩) = 0 := by rw [← mul_includeOld r k P,hp]; rfl
    rw [diagA,mul_diagonal,smul_apply,smul_eq_mul]
    change P i (old r k ⟨a,j⟩) * _ = _ * P i (old r k ⟨a,j⟩)
    rw [h,zero_mul,mul_zero]

private theorem diag_comp (r : A → ℕ) (k : ℕ) (f : Option A → ℂ) :
    diagA (extend r k) f * (1 - includeOld r k * (includeOld r k)ᴴ) =
      f none • (1 - includeOld r k * (includeOld r k)ᴴ) := by
  rw [← comp_diag,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,Matrix.one_mul,
    ← Matrix.mul_assoc,diag_includeOld,Matrix.mul_assoc,← includeOld_diag,Matrix.mul_assoc]

theorem pad_diag (V : U r) (k : ℕ) (f g : Option A → ℂ) (h : f none = g none) :
    (padOld r k V).val * diagA (extend r k) f - diagA (extend r k) g * (padOld r k V).val =
      includeOld r k * (V.val * diagA r (f ∘ some) - diagA r (g ∘ some) * V.val) *
        (includeOld r k)ᴴ := by
  rw [padOld_val,Matrix.add_mul,Matrix.mul_add,comp_diag,diag_comp,h,add_sub_add_right_eq_sub,
    Matrix.mul_assoc _ (includeOld r k)ᴴ,includeOld_diag, ← Matrix.mul_assoc _ (includeOld r k * _),
    ← Matrix.mul_assoc _ (includeOld r k),diag_includeOld, Matrix.mul_sub,Matrix.sub_mul]
  simp only [Matrix.mul_assoc]

theorem pad_diag_norm (V : U r) (k : ℕ) (f g : Option A → ℂ) (h : f none = g none) :
    ‖(padOld r k V).val * diagA (extend r k) f - diagA (extend r k) g * (padOld r k V).val‖ =
      ‖V.val * diagA r (f ∘ some) - diagA r (g ∘ some) * V.val‖ := by
  rw [pad_diag V k f g h]
  let D := V.val * diagA r (f ∘ some) - diagA r (g ∘ some) * V.val
  change ‖includeOld r k * D * (includeOld r k)ᴴ‖ = ‖D‖
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), HS.sq_trace, HS.sq_trace,
    conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc (includeOld r k) Dᴴ,
    Matrix.mul_assoc _ (includeOld r k)ᴴ,← Matrix.mul_assoc (includeOld r k)ᴴ,
    includeOld_iso,Matrix.one_mul,trace_mul_comm,← Matrix.mul_assoc,
    ← Matrix.mul_assoc, includeOld_iso,Matrix.one_mul]


theorem pad_phase {p : ℕ} [NeZero p] (r : A → ℕ) (k : ℕ) (f : A → ZMod p) :
    padOld r k (phase (fun x : Pt r => f x.1)) =
      phase (fun x : Pt (extend r k) => x.1.elim 0 f) := by
  let g : Option A → ℂ := fun a => ZMod.stdAddChar (a.elim 0 f)
  have h : g none = 1 := AddChar.map_zero_eq_one _
  apply Subtype.ext
  change (padOld r k (phase (fun x : Pt r => f x.1))).val = diagA (extend r k) g
  rw [padOld_val]
  change includeOld r k * diagA r (g ∘ some) * (includeOld r k)ᴴ + _ = _
  have hc := diag_comp r k g
  rw [h,one_smul] at hc
  rw [← diag_includeOld,Matrix.mul_assoc,← hc,← Matrix.mul_add,add_sub_cancel,Matrix.mul_one]

theorem NearSigns.padOld {V : U r} {ε : ℝ} (h : NearSigns V ε) (k : ℕ) :
    NearSigns (padOld r k V) ε := by
  intro s
  obtain ⟨g,hg⟩ := h (s ∘ some)
  refine ⟨fun a => a.elim (signs s none) g,?_⟩
  rw [pad_diag_norm V k (signs s) (fun a => a.elim (signs s none) g) rfl]
  exact hg

private theorem sign_conj (V : U r) (s : A → Bool) (g : A → ℂ) :
    ‖V.val * diagA r (signs s) - diagA r g * V.val‖ =
      ‖(V * signU r s * V⁻¹).val - diagA r g‖ := by
  change _ = ‖V.val * diagA r (signs s) * (V⁻¹).val - diagA r g‖
  rw [← HS.right V (_ - diagA r g),Matrix.sub_mul,Matrix.mul_assoc,
    show (V⁻¹).val * V.val = 1 from congrArg Subtype.val (inv_mul_cancel V),Matrix.mul_one]

theorem NearSigns.close {V W : U r} {ε : ℝ} (h : NearSigns V ε) :
    NearSigns W (2 * ε + 8 * ‖W.val - V.val‖^2) := by
  intro s
  obtain ⟨g,hg⟩ := h s
  refine ⟨g,?_⟩
  rw [sign_conj] at hg ⊢
  let S := signU r s
  have hdist : ‖(W * S * W⁻¹).val - (V * S * V⁻¹).val‖ ≤ 2 * ‖W.val - V.val‖ := by
    change ‖W.val * S.val * (W⁻¹).val - V.val * S.val * (V⁻¹).val‖ ≤ _
    apply (norm_sub_le_norm_sub_add_norm_sub _ (V.val * S.val * (W⁻¹).val) _).trans
    rw [← Matrix.sub_mul,HS.right,← Matrix.sub_mul,HS.right,← Matrix.mul_sub,
      Matrix.mul_assoc,HS.left,HS.left,two_mul]
    change ‖W.val - V.val‖ + ‖W.valᴴ - V.valᴴ‖ ≤ _
    rw [← conjTranspose_sub, Matrix.frobenius_norm_conjTranspose]
  have hb := (norm_sub_le_norm_sub_add_norm_sub (W * S * W⁻¹).val
    (V * S * V⁻¹).val (diagA r g)).trans (add_le_add hdist le_rfl)
  apply (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans
  unfold S
  linarith only [hg,sq_nonneg (2 * ‖W.val - V.val‖ - ‖(V * signU r s * V⁻¹).val - diagA r g‖)]

theorem NearSigns.pad_close [Nonempty (Pt r)] {V : U r} {ε : ℝ}
    (h : NearSigns V (ε^2 * N r)) (W : U (extend r k)) :
    NearSigns W ((2 * ε^2 + 8 * HS.dist₂ W (LinearTest.Atom.padOld r k V)^2) * N (extend r k)) := by
  have hn : N r ≤ N (extend r k) := by
    rw [N,N,card_extend]
    exact Nat.cast_le.mpr (Nat.le_add_right _ _)
  have hp := lt_of_lt_of_le (n_pos r) hn
  intro s
  obtain ⟨g,hg⟩ := (h.padOld k).close (W := W) s
  refine ⟨g,hg.trans ?_⟩
  unfold N at hn hp ⊢
  rw [HS.dist₂, div_pow, Real.sq_sqrt hp.le,add_mul, mul_assoc (8:ℝ),
    div_mul_cancel₀ _ hp.ne']
  linarith only [mul_le_mul_of_nonneg_left hn (sq_nonneg ε)]


theorem pad_dist [Nonempty (Pt r)] (k : ℕ) (V W : U r) :
    HS.dist₂ (padOld r k V) (padOld r k W) ≤ HS.dist₂ V W := by
  rw [HS.dist₂,HS.dist₂,padOld, Correction.pad_norm,card_extend]
  exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
    (Real.sqrt_le_sqrt (Nat.cast_le.mpr (Nat.le_add_right _ _)))

theorem pad_sign_pair [Nonempty (Pt r)] {V : U r} {ε : ℝ}
    (h : NearSigns V (ε^2 * N r)) (hi : NearSigns V⁻¹ (ε^2 * N r))
    (W : U (extend r k)) :
    let b := Real.sqrt (2 * ε^2 + 8 * HS.dist₂ W (padOld r k V)^2)
    NearSigns W (b^2 * N (extend r k)) ∧ NearSigns W⁻¹ (b^2 * N (extend r k)) := by
  intro b
  unfold b
  rw [Real.sq_sqrt (by positivity)]
  refine ⟨h.pad_close W,?_⟩
  have hw := hi.pad_close W⁻¹
  rwa [map_inv,HS.invariant.inv] at hw

end LinearTest.Atom
