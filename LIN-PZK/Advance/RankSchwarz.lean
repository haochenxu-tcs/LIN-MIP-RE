import Advance.RankExpand

/-! Schwarz inequalities for powers of the lazy channel. -/
noncomputable section
namespace LinearTest.Internal.Improvement
open Matrix Finset Cheeger
open scoped Matrix ComplexOrder
attribute [local instance] Matrix.frobeniusNormedAddCommGroup
variable {n J : Type} [Fintype n] [DecidableEq n] [Fintype J] [Nonempty J]
  {S F B R P Q : Matrix n n ℂ} {κ α η : ℝ}

open Adjoint
attribute [local instance] Matrix.frobeniusNormedSpace

private def GramBound (X Y : Matrix n n ℂ) : Prop :=
  ∀ H, (Y - Xᴴ*H - Hᴴ*X + Hᴴ*H).PosSemidef

omit [DecidableEq n] in
private theorem rank_gram (X : Matrix n n ℂ) : GramBound X (Xᴴ*X) := by
  intro H
  have h := posSemidef_conjTranspose_mul_self (X-H)
  rw [conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub] at h
  rwa [sub_sub_eq_add_sub,add_sub_right_comm] at h

private theorem rank_gram_act (u : unitaryGroup n ℂ) (X : Matrix n n ℂ) :
    GramBound (act u X) (act u (Xᴴ*X)) := by
  have h : act u (Xᴴ*X) = (act u X)ᴴ * act u X := by
    change u.val * (Xᴴ*X) * u.valᴴ = (u.val*X*u.valᴴ)ᴴ * (u.val*X*u.valᴴ)
    rw [conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc u.valᴴ u.val,show u.valᴴ*u.val=1 from u.property.1,
      Matrix.one_mul]
  rw [h]
  exact rank_gram _

omit [DecidableEq n] in
private theorem GramBound.mid {X Y X' Y' : Matrix n n ℂ}
    (h : GramBound X Y) (h' : GramBound X' Y') :
    GramBound (halfSum X X') (halfSum Y Y') := by
  intro H
  have hh := scale_pos (by norm_num : (0:ℝ) ≤ 1/2) ((h H).add (h' H))
  convert hh using 1
  have he : (1/2:ℝ) • (Hᴴ*H) + (1/2:ℝ) • (Hᴴ*H) = Hᴴ*H := by
    rw [← add_smul,show (1/2:ℝ)+1/2=1 by norm_num,one_smul]
  simp only [halfSum,conjTranspose_smul,star_trivial,conjTranspose_add,Matrix.smul_mul,
    Matrix.mul_smul,Matrix.add_mul,Matrix.mul_add,smul_add,smul_sub]
  conv_lhs => rhs;rw [← he]
  abel

omit [DecidableEq n] in
private theorem GramBound.avg {X Y : J → Matrix n n ℂ}
    (h : ∀ j, GramBound (X j) (Y j)) :
    GramBound (mean X) (mean Y) := by
  intro H
  have hp : (∑ j, (Y j - (X j)ᴴ*H - Hᴴ*X j + Hᴴ*H)).PosSemidef := by
    classical
    induction (univ : Finset J) using Finset.induction_on with
    | empty => rw [sum_empty];exact PosSemidef.zero
    | @insert j S hj ih => rw [sum_insert hj];exact (h j H).add ih
  have hh := scale_pos (by positivity : 0 ≤ (Fintype.card J : ℝ)⁻¹) hp
  rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,sum_const,card_univ,
    ← Nat.cast_smul_eq_nsmul ℝ,smul_add,smul_smul,inv_mul_cancel₀ (by positivity),
    one_smul,smul_sub,smul_sub] at hh
  simpa only [mean,conjTranspose_smul,star_trivial,conjTranspose_sum,Matrix.smul_mul,
    Matrix.mul_smul,Matrix.sum_mul,Matrix.mul_sum] using hh

theorem rank_lazy_schwarz (v : J → unitaryGroup n ℂ) (X : Matrix n n ℂ) :
    (lazyMatrix v (Xᴴ*X) - (lazyMatrix v X)ᴴ * lazyMatrix v X).PosSemidef := by
  have h : GramBound (lazyMatrix v X) (lazyMatrix v (Xᴴ*X)) := by
    rw [lazyMatrix_mean,lazyMatrix_mean]
    exact GramBound.avg fun j =>
      ((rank_gram X).mid (rank_gram_act (v j) X)).mid
        ((rank_gram X).mid (rank_gram_act (v j)⁻¹ X))
  simpa only [sub_add_cancel] using h (lazyMatrix v X)

theorem rank_walk_schwarz (v : J → unitaryGroup n ℂ) (b : ℕ) (X : Matrix n n ℂ) :
    ((lazyMatrix v ^ b) (Xᴴ * X) - ((lazyMatrix v ^ b) X)ᴴ * (lazyMatrix v ^ b) X).PosSemidef := by
  induction b with
  | zero => rw [pow_zero,Module.End.one_apply,Module.End.one_apply,sub_self];exact PosSemidef.zero
  | succ b ih =>
    have h := (lazy_channel v).positive _ ih
    rw [map_sub] at h
    rw [pow_succ',Module.End.mul_apply,Module.End.mul_apply]
    simpa only [sub_add_sub_cancel] using h.add (rank_lazy_schwarz v ((lazyMatrix v ^ b) X))

end LinearTest.Internal.Improvement
