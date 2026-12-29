import LinearTest.AtomMatrix
import LinearTest.Words

/-! # Iterated transport of central functions (E 6.3, P 2.3)
The intermediate functions live on atoms, even when ranks on opposite
sides of a matched pair are unequal. The comparison on numbered points
is made separately from the matrix comparison.
-/
noncomputable section
namespace LinearTest.Atom
open Matrix Finset
open scoped BigOperators Classical
attribute [local instance] Matrix.frobeniusNormedAddCommGroup

variable {X A : Type} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A]
    {r : A → ℕ} {V W : U r} {σ τ : Equiv.Perm (Pt r)} {e d : ℝ}

def push (σ : Equiv.Perm (Pt r)) (f : A → ℂ) (x : Pt r) := f (σ⁻¹ x).1

theorem diag_sq (f : X → ℂ) :
    ‖diagonal f‖^2 = ∑ i, ‖f i‖^2 := by
  rw [HS.sq_entries]
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single i]
  · rw [diagonal_apply_eq]
  · intro j _ hj
    simp [diagonal_apply_ne _ hj.symm]
  · simp

theorem sumErr_eq (σ : Equiv.Perm (Pt r)) (f g : A → ℂ) :
    SumErr σ f g = ‖diagonal (push σ f) - diagA r g‖ ^ 2 := by
  rw [diagA, diagonal_sub, diag_sq]
  apply Fintype.sum_equiv σ
  intro x
  simp [push]

theorem move_eq (σ τ : Equiv.Perm (Pt r)) (f g : A → ℂ) :
    ‖diagonal (push (σ*τ) f) - diagonal (push σ g)‖ =
    ‖diagonal (push τ f) - diagA r g‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), diagA,
    diagonal_sub, diagonal_sub, diag_sq, diag_sq]
  apply Fintype.sum_equiv σ⁻¹
  intro x
  simp only [push, _root_.mul_inv_rev, Equiv.Perm.mul_apply]

omit [DecidableEq A] in
theorem miss_indicator (σ : Equiv.Perm (Pt r)) :
    Miss σ = ∑ x, if Same x (σ x) then (0:ℝ) else 1 := by
  simp only [Miss,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,ite_not]

omit [DecidableEq A] in
theorem miss_mul (σ τ : Equiv.Perm (Pt r)) : Miss (σ*τ) ≤ Miss σ + Miss τ := by
  rw [miss_indicator,miss_indicator,miss_indicator,
    ← Equiv.sum_comp τ (fun x => if Same x (σ x) then (0:ℝ) else 1), ← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  simp only [Equiv.Perm.mul_apply]
  have hu : Same x (τ x) → Same (τ x) (σ (τ x)) → Same x (σ (τ x)) := fun h₁ h₂ => Eq.trans h₁ h₂
  split_ifs <;> norm_num1
  all_goals exfalso; apply_assumption; apply hu <;> assumption

structure Transport (V : U r) (σ : Equiv.Perm (Pt r)) (e : ℝ) : Prop where
  pos : 0 ≤ e
  miss : Miss σ ≤ e^2
  table : ∀ f : A → ℂ, Small f → ∃ g : A → ℂ, Small g ∧
    ‖V.val * diagA r f - diagA r g * V.val‖ ≤ e ∧
    ‖diagonal (push σ f) - diagA r g‖ ≤ e

theorem Transport.one (r : A → ℕ) : Transport (r := r) 1 1 0 := by
  refine ⟨le_rfl,?_,fun f hf => ⟨f,hf,?_,?_⟩⟩
  · simp [miss_indicator,Same]
  · change ‖(1 : Matrix (Pt r) (Pt r) ℂ) * _ - _ * 1‖ ≤ 0
    simp
  · simp [push,diagA]

theorem Transport.mul (hV : Transport V σ e) (hW : Transport W τ d) :
    Transport (V*W) (σ*τ) (e+d) := by
  refine ⟨add_nonneg hV.pos hW.pos, (miss_mul σ τ).trans ?_,?_⟩
  · nlinarith only [hV.miss,hW.miss,mul_nonneg hV.pos hW.pos]
  intro f hf
  obtain ⟨g,hg,m₁,p₁⟩ := hW.table f hf
  obtain ⟨u,hu,m₂,p₂⟩ := hV.table g hg
  refine ⟨u,hu,?_,?_⟩
  · change ‖V.val * W.val * diagA r f - diagA r u * (V.val * W.val)‖ ≤ e+d
    have he : V.val * W.val * diagA r f - diagA r u * (V.val * W.val) =
        (V.val * diagA r g - diagA r u * V.val) * W.val +
          V.val * (W.val * diagA r f - diagA r g * W.val) := by
      rw [sub_mul,mul_sub]
      simp only [Matrix.mul_assoc]
      abel
    rw [he]
    refine (norm_add_le _ _).trans ?_
    rw [HS.right,HS.left]
    exact add_le_add m₂ m₁
  · refine (norm_sub_le_norm_sub_add_norm_sub _ (diagonal (push σ g)) _).trans ?_
    rw [move_eq]
    linarith

variable {I : Type}
theorem word_transport {Y : I → U r} {S : I → Equiv.Perm (Pt r)} {b : I → ℝ}
    (h : ∀ i, Transport (Y i) (S i) (b i)) (w : List I) :
    Transport (Words.word Y w) (Words.word S w) (w.map b).sum := by
  induction w with
  | nil => exact Transport.one r
  | cons i w ih => exact (h i).mul ih

theorem Transport.conjugate (h : Transport V σ e) {f : A → ℂ} (hf : Small f) :
    ‖V.val * diagA r f * (V⁻¹).val - diagonal (push σ f)‖ ≤ 2 * e := by
  obtain ⟨g,_,hm,hp⟩ := h.table f hf
  apply (norm_sub_le_norm_sub_add_norm_sub _ (diagA r g) _).trans
  rw [norm_sub_rev (diagA r g), ← HS.right V (_ - diagA r g), sub_mul,
    Matrix.mul_assoc, show (V⁻¹).val * V.val = 1 from congrArg Subtype.val (inv_mul_cancel V),
    Matrix.mul_one]
  exact (add_le_add hm hp).trans_eq (two_mul _).symm

end LinearTest.Atom
