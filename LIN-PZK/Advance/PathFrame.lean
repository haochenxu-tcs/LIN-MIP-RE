import Advance.PathTransfer

/-! # Express transport in arbitrary finite frames

The change of coordinates need not be equivariant. The middle frame cancels
exactly on a composite, without any control on the size of the frame group. -/
noncomputable section
set_option maxHeartbeats 240000
namespace LinearTest.Path
open Filter Equiv Hamming Finset Expand Decomp ExpanderMass Hon.FiniteImage Test Atom
open Words (word)
open scoped Classical Topology

section
variable {H K R S : Type} [Group H] [Group K] [Group R] [Group S]

def relabel (e : H ≃* R) (f : K ≃* S) (φ : H ≃* K) : R ≃* S :=
  (e.symm.trans φ).trans f

@[simp] theorem relabel_apply (e : H ≃* R) (f : K ≃* S) (φ : H ≃* K) (x : H) :
    relabel e f φ (e x) = f (φ x) := by simp [relabel]

def adjust (e : H ≃* R) (f : K ≃* R) (φ : H → K) : R ≃* R :=
  if h : IsIso φ then relabel e f h.choose else MulEquiv.refl _

theorem adjust_apply (e : H ≃* R) (f : K ≃* R) {φ : H → K} (h : IsIso φ) (x : H) :
    adjust e f φ (e x) = f (φ x) := by
  rw [adjust,dif_pos h,relabel_apply,h.choose_spec]

end

variable {Γ I D J : Type} [Group Γ] [Fintype I] {a : I → Γ} {h : ℝ}
    {X : ℕ → Type} [∀ i, Fintype (X i)] {l : Filter ℕ}
    {T : Tower a h X l} {δ : ℕ → ℝ} {U : ∀ i, D → Perm (X i)}
    {u : ∀ i, J → Perm (X i)}

namespace Network
variable (N : Network T U δ) {v w : W D}

abbrev basis (i : ℕ) (A : (T.S i).Cell) (R : Type) [Group R] :=
  twoCenter (N.G.L i A).H ≃* R

def twist (i : ℕ) (w : W D) (A B : (T.S i).Cell) {R : Type} [Group R]
    (e : N.basis i A R) (f : N.basis i B R) : R ≃* R :=
  adjust e f (N.theta i w A B)

theorem twist_apply {i : ℕ} {A B : (T.S i).Cell} {R : Type} [Group R]
    (e : N.basis i A R) (f : N.basis i B R) (he : IsIso (N.theta i w A B))
    (x : twoCenter (N.G.L i A).H) :
    N.twist i w A B e f (e x) = f (N.theta i w A B x) :=
  adjust_apply e f he x

variable [l.IsCountablyGenerated]

theorem twist_composition (v w : W D) :
    ∀ᶠ i in l, ∀ A B C,
      (T.S i).Chain (U i) (δ i) v A B ∧ (T.S i).Chain (U i) (δ i) w B C →
      ∀ {R : Type} [Group R] (e : N.basis i A R) (f : N.basis i B R) (g : N.basis i C R),
        N.twist i (w ++ v) A C e g =
          (N.twist i v A B e f).trans (N.twist i w B C f g) := by
  filter_upwards [N.theta_iso v,N.theta_iso w,N.theta_iso (w ++ v),N.theta_composition v w]
    with i hi hj hk hp
  intro A B C hv R inst e f g
  apply MulEquiv.ext
  intro y
  obtain ⟨x,rfl⟩ := e.surjective y
  rw [MulEquiv.trans_apply,N.twist_apply e g (hk _ _ (hv.2.append hv.1)),
    N.twist_apply e f (hi A B hv.1),N.twist_apply f g (hj B C hv.2),hp _ _ _ hv]
  rfl

theorem twist_returns (he : Tower.Returns l U w) :
    ∀ᶠ i in l, ∀ A B, (T.S i).Chain (U i) (δ i) w A B →
      B = A ∧ ∀ {R : Type} [Group R] (e : N.basis i A R),
        N.twist i w A A e e = MulEquiv.refl R := by
  filter_upwards [N.theta_iso w,N.theta_returns he] with i hi hj
  intro A B hp
  obtain ⟨rfl,hq⟩ := hj A B hp
  refine ⟨rfl,?_⟩
  intro R inst e
  apply MulEquiv.ext
  intro y
  obtain ⟨x,rfl⟩ := e.surjective y
  rw [N.twist_apply e e (hi _ _ hp),hq]
  rfl

theorem twist_congruent (he : Tower.EqualAtLimit l U v w) :
    ∀ᶠ i in l, ∀ A B,
      (T.S i).Chain (U i) (δ i) v A B ∧ (T.S i).Chain (U i) (δ i) w A B →
      ∀ {R : Type} [Group R] (e : N.basis i A R) (f : N.basis i B R),
        N.twist i v A B e f = N.twist i w A B e f := by
  filter_upwards [N.theta_congruent he] with i hi
  intro A B hp R inst e f
  unfold twist
  rw [hi _ _ hp]

theorem twist_bits {j k : J} (hm : Remembers T U u) (hg : Represents N.G u)
    (he : Rule l U u w j k) :
    ∀ᶠ i in l, ∀ A B, (T.S i).Chain (U i) (δ i) w A B →
      ∀ {R : Type} [Group R] (e : N.basis i A R) (f : N.basis i B R),
        N.twist i w A B e f (e (N.G.mark u i A j)) = f (N.G.mark u i B k) := by
  filter_upwards [N.theta_iso w,N.all_bits hm hg he] with i hi hj
  intro A B hp R inst e f
  rw [N.twist_apply e f (hi _ _ hp),hj _ _ hp]

end Network
end LinearTest.Path
