import LinearTest.AtomTransport
import LinearTest.AtomMatch
import LinearTest.AtomSign

/-! # Uniform two-sided rounding and relator detection (E 6.3 and P 2.3) -/
noncomputable section
namespace LinearTest.Atom
open Matrix Finset
open scoped BigOperators Classical Matrix
attribute [local instance] Matrix.frobeniusNormedAddCommGroup

variable {A : Type} [Fintype A] [DecidableEq A] {r : A → ℕ} {V : U r}
  {σ : Equiv.Perm (Pt r)} {ε δ e : ℝ}

theorem NearSigns.cost (h : NearSigns V ε) (s : A → Bool) :
    ∃ g, Cost (weights V) (signs s) g ≤ ε := by
  obtain ⟨g,hg⟩ := h s
  exact ⟨g, by rwa [cost_eq]⟩

theorem NearSigns.loss (h : NearSigns V ε) (hi : NearSigns V⁻¹ δ) :
    lost r (weights V) ≤ 4 * (ε + δ) := by
  apply lost_le (coupling V) h.cost
  rw [← weights_inv]
  exact hi.cost

private theorem mk_transport (h : 0 ≤ e) (hm : Miss σ ≤ e^2)
    (ht : ∀ f : A → ℂ, Small f → ∃ g : A → ℂ, Small g ∧
      Cost (weights V) f g ≤ e^2 ∧ SumErr σ f g ≤ e^2) :
    Transport V σ e := by
  refine ⟨h,hm,fun f hf => ?_⟩
  obtain ⟨g,hg,h₁,h₂⟩ := ht f hf
  rw [cost_eq] at h₁
  rw [sumErr_eq] at h₂
  exact ⟨g,hg,le_of_sq_le_sq h₁ h,le_of_sq_le_sq h₂ h⟩

theorem round_of_loss (hl : 4 * lost r (weights V) ≤ e^2) (he : 0 ≤ e) :
    ∃ σ : Equiv.Perm (Pt r), Transport V σ e ∧ Transport V⁻¹ σ⁻¹ e := by
  obtain ⟨σ,⟨hm,ht⟩,⟨hm',ht'⟩⟩ := numbered_pair (coupling V)
  refine ⟨σ, mk_transport he (by linarith only [hm,hl,sq_nonneg e]) ?_,
    mk_transport he (by linarith only [hm',hl,sq_nonneg e]) ?_⟩
  · intro f hf
    obtain ⟨g,hg,u,v⟩ := ht f hf
    exact ⟨g,hg,u.trans hl,v.trans hl⟩
  · intro f hf
    obtain ⟨g,hg,u,v⟩ := ht' f hf
    rw [weights_inv]
    exact ⟨g,hg,u.trans hl,v.trans hl⟩

/-- One choice of permutation for every contraction. Its inverse works for the inverse matrix. -/
theorem round (h : NearSigns V ε) (hi : NearSigns V⁻¹ δ) :
    ∃ σ : Equiv.Perm (Pt r), Transport V σ (4 * Real.sqrt (ε + δ)) ∧
      Transport V⁻¹ σ⁻¹ (4 * Real.sqrt (ε + δ)) := by
  apply round_of_loss _ (by positivity)
  obtain ⟨_,hu⟩ := h (fun _ => false)
  obtain ⟨_,hv⟩ := hi (fun _ => false)
  have hp := add_nonneg ((sq_nonneg _).trans hu) ((sq_nonneg _).trans hv)
  rw [mul_pow,Real.sq_sqrt hp]
  linarith only [h.loss hi]

def signU (r : A → ℕ) (s : A → Bool) : U r := by
  let f := fun x : Pt r => signs s x.1
  have he : (diagonal f)ᴴ = diagonal f := by
    have hf : star f = f := by
      funext i
      simp only [Pi.star_apply,f,signs]
      split <;> simp
    rw [diagonal_conjTranspose,hf]
  have hq : diagonal f * diagonal f = 1 := by
    rw [diagonal_mul_diagonal]
    convert diagonal_one (n := Pt r) (α := ℂ) using 2
    funext i
    simp only [f, signs]
    split <;> simp
  exact ⟨diagonal f, by change (diagonal f)ᴴ * _ = 1; rwa [he],
    by change _ * (diagonal f)ᴴ = 1; rwa [he]⟩

theorem sign_move (V : U r) (s : A → Bool) :
    ‖V.val * diagA r (signs s) * (V⁻¹).val - diagA r (signs s)‖ ≤ 2 * ‖V.val - 1‖ := by
  let D := (signU r s).val
  change ‖V.val * D * (V⁻¹).val - D‖ ≤ _
  rw [← HS.right V (_ - D),sub_mul,Matrix.mul_assoc,
    show (V⁻¹).val * V.val = 1 from congrArg Subtype.val (inv_mul_cancel V), Matrix.mul_one,
    show V.val * D - D * V.val = (V.val - 1) * D + D * (1 - V.val) by
      rw [sub_mul,mul_sub,one_mul,mul_one]; abel, two_mul]
  apply (norm_add_le _ _).trans
  unfold D
  rw [HS.right, HS.left,norm_sub_rev (1 : Matrix _ _ ℂ)]

def moved (σ : Equiv.Perm (Pt r)) : ℝ :=
  ((univ.filter fun x => σ x ≠ x).card : ℝ)

omit [Fintype A] [DecidableEq A] in
theorem same_ext {x y : Pt r} (ha : x.1 = y.1) (hi : Same x y) : x = y := by
  obtain ⟨a,i⟩ := x
  obtain ⟨b,j⟩ := y
  change a = b at ha
  subst b
  exact congrArg (Sigma.mk a) (Fin.ext hi)

theorem detect (σ : Equiv.Perm (Pt r)) :
    moved σ ≤ Miss σ + (𝔼 s : A → Bool, SumErr σ (signs s) (signs s)) / 2 := by
  simp only [moved,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,
    miss_indicator,SumErr,expect_sum_comm,sign_average,sum_div,← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  by_cases hx : σ x = x
  · simp [hx, Same]
    split <;> norm_num
  · have hn : ¬ (Same x (σ x) ∧ x.1 = (σ x).1) := fun h => hx (same_ext h.2 h.1).symm
    split_ifs <;> norm_num1
    all_goals tauto

theorem Transport.moved_le (h : Transport V σ e) :
    moved σ ≤ 5 * e^2 + 4 * ‖V.val - 1‖^2 := by
  have hs (s : A → Bool) : SumErr σ (signs s) (signs s) ≤ (2 * e + 2 * ‖V.val - 1‖)^2 := by
    rw [sumErr_eq]
    apply pow_le_pow_left₀ (norm_nonneg _)
    apply (norm_sub_le_norm_sub_add_norm_sub _
      (V.val * diagA r (signs s) * (V⁻¹).val) _).trans
    rw [norm_sub_rev]
    exact add_le_add (h.conjugate (fun a => by simp [signs]; split <;> simp)) (sign_move V s)
  have hu := expect_le_expect (s := univ) (fun s _ => hs s)
  rw [Fintype.expect_const] at hu
  linarith only [detect σ,h.miss,hu,sq_nonneg (e-‖V.val-1‖)]

end LinearTest.Atom
