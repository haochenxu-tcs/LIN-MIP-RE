import Advance.PathUniform
import Advance.PathCentral

/-! # Transport on the actual elementary abelian groups

We restrict each canonical map to the characteristic subgroup of central
involutions. The arbitrary value for an invalid map is never used on any
surviving path of a given fixed word after a sufficiently late stage. -/
noncomputable section
set_option maxHeartbeats 350000
namespace LinearTest.Path
open Filter Equiv Hamming Finset Expand Decomp ExpanderMass Hon.FiniteImage Test Atom
open Words (word)
open scoped Classical Topology

section
variable {H K : Type} [Group H] [Group K]

def restriction (φ : H → K) (x : twoCenter H) : twoCenter K :=
  if h : φ x.val ∈ twoCenter K then ⟨φ x.val,h⟩ else 1

theorem IsIso.val {φ : H → K} (h : IsIso φ) (x : twoCenter H) :
    (restriction φ x).val = φ x.val := by
  obtain ⟨e,he⟩ := h
  have hm : φ x.val ∈ twoCenter K := (he _ ▸ (twoCharacteristic e x.val).mpr x.property)
  simp only [restriction,dif_pos hm]

theorem IsIso.restriction {φ : H → K} (h : IsIso φ) : IsIso (Path.restriction φ) := by
  obtain ⟨e,he⟩ := h.restrict
  exact ⟨e,fun x => Subtype.ext ((he x).trans (h.val x).symm)⟩

end

variable {Γ I D : Type} [Group Γ] [Fintype I] {a : I → Γ} {h : ℝ}
    {X : ℕ → Type} [∀ i, Fintype (X i)] {l : Filter ℕ}
    {T : Tower a h X l} {δ : ℕ → ℝ} {U : ∀ i, D → Perm (X i)}

namespace Network
variable (N : Network T U δ) {v w : W D}

abbrev theta (i : ℕ) (w : W D) (A B : (T.S i).Cell) :=
  restriction (N.arrow i w A B)

abbrev thetaError (i : ℕ) (w : W D) (A B : (T.S i).Cell) (x : twoCenter (N.G.L i A).H) :=
  metric (Function.Embedding.subtype _) (Function.Embedding.subtype _) (execute U w i)
    ((N.G.L i A).u x.val) ((N.G.L i B).u (N.theta i w A B x).val)

variable [l.IsCountablyGenerated]
include N

theorem theta_iso (w : W D) :
    ∀ᶠ i in l, ∀ A B, (T.S i).Chain (U i) (δ i) w A B → IsIso (N.theta i w A B) :=
  (N.all_iso w).mono fun _ hi A B hp => (hi A B hp).restriction

theorem theta_small (w : W D) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in l, ∀ A B, (T.S i).Chain (U i) (δ i) w A B →
      ∀ x, N.thetaError i w A B x < ε := by
  filter_upwards [N.all_small w he,N.all_iso w] with i hi he'
  intro A B hp x
  unfold thetaError theta
  rw [(he' A B hp).val x]
  exact hi A B hp _

theorem theta_composition (v w : W D) :
    ∀ᶠ i in l, ∀ A B C,
      (T.S i).Chain (U i) (δ i) v A B ∧ (T.S i).Chain (U i) (δ i) w B C →
        N.theta i (w ++ v) A C = N.theta i w B C ∘ N.theta i v A B := by
  filter_upwards [N.all_composition v w,N.all_iso v,N.all_iso w,N.all_iso (w ++ v)]
    with i hi hv hw ha
  intro A B C hp
  funext x
  apply Subtype.ext
  simp only [theta,Function.comp_apply,(ha _ _ (hp.2.append hp.1)).val,
    (hw B C hp.2).val,(hv A B hp.1).val]
  rw [hi _ _ _ hp]
  rfl

theorem theta_congruent (he : Tower.EqualAtLimit l U v w) :
    ∀ᶠ i in l, ∀ A B,
      (T.S i).Chain (U i) (δ i) v A B ∧ (T.S i).Chain (U i) (δ i) w A B →
        N.theta i v A B = N.theta i w A B :=
  (N.all_congruent he).mono fun _ hi A B hp => congrArg restriction (hi A B hp)

theorem theta_returns (he : Tower.Returns l U w) :
    ∀ᶠ i in l, ∀ A B, (T.S i).Chain (U i) (δ i) w A B →
      B = A ∧ N.theta i w A A = id := by
  filter_upwards [N.all_returns he,N.all_iso w] with i hi he'
  intro A B hp
  obtain ⟨rfl,heq⟩ := hi A B hp
  refine ⟨rfl,funext fun x => Subtype.ext ?_⟩
  exact ((he' _ _ hp).val x).trans (congrFun heq x.val)

end Network
end LinearTest.Path
