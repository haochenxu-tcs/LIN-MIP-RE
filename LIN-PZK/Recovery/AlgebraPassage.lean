import Recovery.AlgebraSum
import Recovery.AlgebraContraction

/-! # Stacking corner unitaries and transferring the energy both ways -/
noncomputable section
namespace LinearTest.Internal.Improvement.StackMaps
open Matrix Finset
open scoped Matrix ComplexOrder
attribute [local instance] Matrix.frobeniusNormedAddCommGroup

variable {I n m : Type} [Fintype I] [DecidableEq I] [Fintype n] [DecidableEq n]
  [Fintype m] [DecidableEq m] {q : I → Matrix m m ℂ} {J : I → Matrix m n ℂ}

theorem stack_unitary (h : StackMaps q J) (hq : ∀ i, Projection (q i))
    (W : I → Matrix m m ℂ)
    (hi : ∀ i, (W i)ᴴ*W i=q i) (hf : ∀ i, q i*W i=W i) :
    ∃ v : unitaryGroup n ℂ, (∀ i, J i*v.val=W i*J i) ∧
      ∀ i, Commute v.val (block J i) := by
  let V := ∑ i, (J i)ᴴ * W i * J i
  have hv (i) : J i*V=W i*J i := by
    rw [show V = ∑ i, (J i)ᴴ * W i * J i from rfl,Matrix.mul_sum,sum_eq_single i]
    · rw [← Matrix.mul_assoc,← Matrix.mul_assoc,h.range,hf]
    · intro j _ hj
      rw [← Matrix.mul_assoc,← Matrix.mul_assoc,h.cross i j (Ne.symm hj),Matrix.zero_mul,
        Matrix.zero_mul]
    · exact fun hn => False.elim (hn (mem_univ _))
  clear_value V
  have hd (i) : Vᴴ*block J i*V=block J i := by
    calc
      _ = (J i*V)ᴴ*(J i*V) := by rw [block,conjTranspose_mul];simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [hv,conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (W i)ᴴ,hi,
          h.full hq,block]
  have ht : V ∈ unitaryGroup n ℂ := by
    apply mem_unitaryGroup_iff'.mpr
    have he := congrArg (fun Z => Vᴴ*Z*V) h.partition
    dsimp only at he
    rw [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_one] at he
    exact he.symm.trans ((sum_congr rfl fun i _ => hd i).trans h.partition)
  refine ⟨⟨V,ht⟩,hv,fun i => ?_⟩
  have he := congrArg (fun Z => V*Z) (hd i)
  dsimp only at he
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,show V*Vᴴ=1 from ht.2,Matrix.one_mul] at he
  exact he.symm

theorem passage (h : StackMaps q J) (hq : ∀ i, Projection (q i)) (u : unitaryGroup m ℂ) :
    ∃ v : unitaryGroup n ℂ, (∀ i, Commute v.val (block J i)) ∧
    ‖v.val * columnMap J - columnMap J * u.val‖^2 ≤ ∑ i, ‖bracket u.val (q i)‖^2 ∧
    ∀ Z : Matrix n m ℂ, Projection (Zᴴ*Z) →
      (∑ i, ‖bracket u.val (J i * Z)‖^2) ≤
        2 * (∑ i, ‖bracket u.val (q i)‖^2) + 2 * ‖v.val*Z-Z*u.val‖^2 := by
  choose W hi _ hg hf h1 h2 using fun i => corner_unitary (hq i) u
  obtain ⟨v,hv,hc⟩ := h.stack_unitary hq W hi hf
  refine ⟨v,hc,?_,?_⟩
  · rw [h.split_norm]
    refine sum_le_sum fun i _ => ?_
    rw [Matrix.mul_sub,← Matrix.mul_assoc,hv,Matrix.mul_assoc,h.component,hg,
      ← Matrix.mul_assoc,h.component]
    exact h1 i
  intro Z hz
  rw [h.split_norm (v.val*Z-Z*u.val),Finset.mul_sum,Finset.mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  let X := (u.val*q i-W i)*J i*Z
  let D := J i*(v.val*Z-Z*u.val)
  have hx : ‖X‖^2 ≤ ‖bracket u.val (q i)‖^2 := by
    have hs := (hz.sub Projection.one (Matrix.mul_one _)).pos
    have ht := ((h.initial hq i).sub Projection.one (Matrix.mul_one _)).pos
    refine le_trans ?_ (h2 i)
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((contract_right hs _).trans (contract_right (C:=J i) ht _)) 2
  have he : bracket u.val (J i*Z) = X+D := by
    unfold X D bracket
    rw [Matrix.sub_mul,Matrix.mul_assoc u.val,h.full hq,Matrix.sub_mul,Matrix.mul_sub,
      ← Matrix.mul_assoc (J i) v.val,hv]
    simp only [Matrix.mul_assoc]
    abel
  rw [he]
  change ‖X+D‖^2 ≤ _ + 2 * ‖D‖^2
  linarith only [hx,pow_le_pow_left₀ (norm_nonneg _) (norm_add_le X D) 2,
    sq_nonneg (‖X‖-‖D‖)]

end LinearTest.Internal.Improvement.StackMaps
