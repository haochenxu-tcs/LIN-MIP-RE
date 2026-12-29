import Advance.LineClass
import Advance.LineBudget

/-! # Normalization from a partial injection of components -/
noncomputable section
namespace LinearTest.Path
open Matrix Finset Equiv Center PanelRepair
open scoped Matrix Classical BigOperators
attribute [local instance] Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 4096

variable {I Z : Type} [Fintype I] [Fintype Z]
    {X Y : I → Type} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    {e : ∀ i, X i ↪ Z} {f : ∀ i, Y i ↪ Z}

open ExpanderMass
variable {A : I → Type} [∀ i, Group (A i)] [∀ i, Fintype (A i)]
    [DecidableEq Z] [∀ i, Nonempty (X i)] [Nonempty Z]

def NormalizesShifts (e : ∀ i, X i ↪ Z) (P : ∀ i, Free (A i) (X i)) (U : Perm Z) (t : ℝ) :=
  ∀ M, InShifts e P M →
    (OpBound M 1 → ∃ N, InShifts e P N ∧ OpBound N 1 ∧
       Internal.delta (pointColumns U * M * (pointColumns U)ᴴ) N ^2 ≤ t) ∧
    (Mᴴ = M → M*M = 1 → ∃ N, InShifts e P N ∧ Nᴴ = N ∧ N*N = 1 ∧
       Internal.delta (pointColumns U * M * (pointColumns U)ᴴ) N ^2 ≤ t)

theorem normalize_injection (he : Halo.Separate e) (P : ∀ i, Free (A i) (X i))
    (U : Perm Z) {R : I → Prop} (k : {i // R i} → I) (hk : Function.Injective k)
    (θ : ∀ j : {i // R i}, A j.val ≃* A (k j)) {b t : ℝ} (hb : 0 ≤ b)
    (hp : ∀ (j : {i // R i}) a, metric (e j.val) (e (k j)) U ((P j.val).perm a)
      ((P (k j)).perm (θ j a)) ≤ b)
    (ht : 4 * (density (Halo.missing (fun j : {i // R i} => e j.val)) + 3*b) ≤ t) :
    NormalizesShifts e P U t := by
  let s := fun j : {i // R i} => e j.val
  let d := fun j => e (k j)
  have h₁ : Halo.Separate s := reindex_separate he Subtype.val_injective
  have h₂ : Halo.Separate d := reindex_separate he hk
  let V := fun j : {i // R i} => P j.val
  let W := fun j => P (k j)
  intro M hM
  choose c hc using hM.1
  let u := fun j : {i // R i} => c j.val
  let v := fun j => u j ∘ (θ j).symm
  constructor
  · intro hm
    obtain ⟨_,_,h⟩ := uniform_ambient h₁ h₂ U V W θ (fun _ => b) hp
    obtain ⟨hn,_,hbound⟩ := h M u hm (fun j => hc j.val)
    exact ⟨_,ambient_member he hk P v,hn,(normalized_cost h₁ hb hbound).trans ht⟩
  · intro hs hu
    obtain ⟨hn,hu',hbound⟩ :=
      uniform_sign (e:=s) h₂ U V W θ (fun _ => b) hp M u hs hu (fun j => hc j.val)
    exact ⟨_,complete_member he hk P v,hn,hu',(normalized_cost h₁ hb hbound).trans ht⟩

theorem normalize_partial (he : Halo.Separate e) (P : ∀ i, Free (A i) (X i))
    (U : Perm Z) (R : I → I → Prop)
    (hr : ∀ i i' j, R i j → R i' j → i = i') {b t : ℝ} (hb : 0 ≤ b)
    (hp : ∀ i j, R i j → ∃ θ : A i ≃* A j, ∀ a,
      metric (e i) (e j) U ((P i).perm a) ((P j).perm (θ a)) ≤ b)
    (ht : 4 * (density (Halo.missing (fun j : {i // ∃ k, R i k} => e j.val)) + 3*b) ≤ t) :
    NormalizesShifts e P U t := by
  let k := fun j : {i // ∃ k, R i k} => j.property.choose
  have hs (j : {i // ∃ k, R i k}) : R j.val (k j) := j.property.choose_spec
  have hk : Function.Injective k := by
    intro i j hij
    apply Subtype.ext
    apply hr _ _ _ (hs i)
    rw [hij]; exact hs j
  choose θ hθ using fun j => hp _ _ (hs j)
  exact normalize_injection he P U k hk θ hb hθ ht

end LinearTest.Path
