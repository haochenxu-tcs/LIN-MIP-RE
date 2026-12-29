import Advance.PathFrame

/-! # Reverse paths and inverses in chosen frames -/
noncomputable section
set_option maxHeartbeats 250000
namespace LinearTest.Path.Network
open Filter Equiv Hamming Finset Expand Decomp ExpanderMass Hon.FiniteImage Test Atom
open Words (word)
open scoped Classical Topology

variable {Γ I D : Type} [Group Γ] [Fintype I] {a : I → Γ} {h : ℝ}
    {X : ℕ → Type} [∀ i, Fintype (X i)] {l : Filter ℕ} [l.IsCountablyGenerated]
    {T : Tower a h X l} {δ : ℕ → ℝ} {U : ∀ i, D → Perm (X i)}
    (N : Network T U δ)

theorem twist_inverse (w : W D) :
    ∀ᶠ i in l, ∀ A B, (T.S i).Chain (U i) (δ i) w A B →
      ∀ {R : Type} [Group R] (e : N.basis i A R) (f : N.basis i B R),
        N.twist i (Test.inv w) B A f e = (N.twist i w A B e f).symm := by
  filter_upwards [N.all_iso w,N.all_iso (Test.inv w),N.all_inverse w] with i hi hj hk
  intro A B hp R inst e f
  have h₁ := hi A B hp
  have h₂ := hj B A hp.symm
  have hx (x : twoCenter (N.G.L i A).H) :
      N.theta i (Test.inv w) B A (N.theta i w A B x) = x := by
    apply Subtype.ext
    unfold theta
    rw [h₂.val,h₁.val]
    exact hk A B hp x.val
  apply MulEquiv.ext
  intro y
  obtain ⟨z,rfl⟩ := (N.twist i w A B e f).surjective y
  obtain ⟨x,rfl⟩ := e.surjective z
  rw [MulEquiv.symm_apply_apply,N.twist_apply (w:=w) e f h₁.restriction,N.twist_apply (w:=Test.inv w) f e h₂.restriction,hx]

end LinearTest.Path.Network
