import Advance.LocalCore
import Advance.QuotColor
import Advance.QuotBridge
import Advance.ExpandBridge
/-! Instantiation with the very same cover, palette and generators as the
readout of the parity sampler. The core may be larger or smaller than the
original expanding component. -/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 360000
namespace LinearTest.Hon.FiniteImage
open Filter ExpanderMass Expand Equiv Decomp ChartsRecovery Atom
open Generate Draw Test Words BitGame Parity
open scoped Classical Topology BigOperators
attribute [local irreducible] System.time System.span

variable {r k p : ℕ} [Fact p.Prime] {J O : Type} [Fintype J]
    (σ : J → Shape r) (P : Relators r J (H r p J)) (C : Lift.Laws (directionMap r p J))
    (B : Family r k O J) (ℓ : ℕ) {l : Filter ℕ}
    {R : Plan.Presentation.MatrixData ((concrete k p σ P C).pad B) p}
    {S : ∀ i, ((concrete k p σ P C).pad B i).Points p} {d : ℕ → ℝ}
    (hs : ((concrete k p σ P C).presentation B ℓ).Readout R l S d)
    (hc : phiC r p J ⊆ C)
    {h : ℝ} {T : Tower (phiMark r p J) h (fun i => Pt (S i).dim) l}
    (hT : Accurate σ P C B S T) {f : ℕ → ℕ}
    {δ η : ℝ} (hp : Repair.Flags.Sufficient (exponent r J) p δ η)

def distance (r p : ℕ) [Fact p.Prime] (J : Type) [Fintype J] (η : ℝ) : ℝ :=
  Repair.lower (1/Real.sqrt p) η / (2*(Fintype.card (Q r p J):ℝ))

variable (hh : 0 < h) (hf : Tendsto f atTop l) (A : ∀ n, (T.S (f n)).Cell)
    {ε : ℕ → ℝ}
    {M : ∀ n, Marks J (Source r p J) (Cell T f A n)
      (onCell T f A n ∘ phiMark r p J) (ε n)}
    {q : ℕ} (D : Ready M h q)

include hs hc hT hp hh hf in
theorem core_code :
    D.Coded (fixed r p J) (fun i n => onPair (r:=r) (p:=p) (J:=J) T f A i (n+q))
      (distance r p J η) := by
  have hw (j : Source r p J) :
      PanelRepair.near
        (Pruning.PanelEdits.evaluate ((fixed r p J).read
          (onPair (r:=r) (p:=p) (J:=J) T f A)) [genSlot j])
        (fun n => prodCongr (onCell T f A n (phiMark r p J j)) (shift j)) := by
    unfold PanelRepair.near
    simp only [prodCongr_apply]
    exact onPair_words σ P C B ℓ hs hc hT hf A j
  exact D.local_code (fixed r p J) (onCell T f A) (phiMark r p J)
    (liftPair (r:=r) (p:=p) (J:=J)) hp (fixed_degree r p J) hh (fun _ _ => rfl)
    (phiMark_generates r p J) (onCell_acts T f A hf)
    (onPair_acts σ P C B ℓ hs hc hT hf A)
    (onPair_common σ P C B ℓ hs hc hT hf A) (fun j => [genSlot j]) shift hw

def FieldFit (S : ∀ i, ((concrete k p σ P C).pad B i).Points p)
    {T : Tower (phiMark r p J) h (fun i => Pt (S i).dim) l}
    {f : ℕ → ℕ} (A : ∀ n, (T.S (f n)).Cell)
    {ε : ℕ → ℝ} {M : ∀ n, Marks J (Source r p J) (Cell T f A n)
        (onCell T f A n ∘ phiMark r p J) (ε n)}
    {q : ℕ} (D : Ready M h q) (η : ℝ) : Prop :=
  ∃ (F : ∀ n, D.Z n → ZMod p) (E : ∀ n, PanelRepair.Slice ↥(D.Y n) (M (n+q)).A p)
    (g : ∀ n, Fin (E n).size → ZMod p),
    (∀ n x, F n (D.e n x) = liftColor (S (f (n+q))).dim (S (f (n+q))).f x.val) ∧
    (∀ n, (E n).Valid (D.act n) (distance r p J η)) ∧
    Tendsto (fun n => (E n).retained) atTop (𝓝 1) ∧
    (∀ n, g n ∈ (E n).code) ∧
    Tendsto (fun n => repair ((E n).decode (D.z n) (g n)) (F n)) atTop (𝓝 0) ∧
    ∀ b : ℝ, 0 < b → ∀ᶠ n in atTop, b ≤ (𝔼 y : ↥(D.Y n), Repair.ind (F n y.val ≠ 0)) →
      (0 < (E n).size ∧ g n ≠ 0)

include hs hc hT hp hh hf in
theorem core_color (hcol : ColorTests σ P C B S T) : FieldFit σ P C B S A D η := by
  obtain ⟨_,E,hE,hd,hr⟩ := core_code σ P C B ℓ hs hc hT hp hh hf A D
  let v := fun n (x : Cell T f A n) => liftColor (S (f n)).dim (S (f n)).f x.val
  let F := fun n => Function.extend (D.e n) (v (n+q)) (fun _ => 0)
  have he (n) (x) : F n (D.e n x) = v (n+q) x :=
    (D.e n).injective.extend_apply _ _ _
  have hi := goodInput σ P C B ℓ hs hc hT hcol hf A
  have ht : (fun n => F n ∘ D.e n) = (fun n => v (n+q)) :=
    funext fun n => funext fun x => he n x
  have H := hr F (by rw [ht]; exact fun t => (hi t).comp (tendsto_add_atTop_nat q))
  obtain ⟨g,hg,hrep,ha⟩ := H
  exact ⟨F,E,g,he,hE,hd,hg,hrep,ha⟩

end LinearTest.Hon.FiniteImage
