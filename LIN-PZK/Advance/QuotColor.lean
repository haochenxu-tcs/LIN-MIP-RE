import Advance.QuotRawColor
import Advance.QuotStep

/-! Input of the scalar repair theorem from the actual color readout,
before modifying the pair permutations for auxiliary equivariance. -/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 550000
namespace LinearTest.Hon.FiniteImage
open Draw Test Words BitGame ChartsRecovery Parity Filter Atom Panel Generate Equiv
open Expand Decomp ExpanderMass Star Pruning Finset
open scoped Classical Topology
attribute [local irreducible] System.time

variable (r p : ℕ) [Fact p.Prime] (J : Type) [Fintype J]

def linearLabel : ∀ t : Slot, D p (Wide r p J) (kind t) →ₗ[ZMod p] H r p J
  | (0,true) => (sectionMap r p J).prod 0
  | (1,true) => (sectionMap r p J).prod 0
  | (0,false) => LinearMap.prod 0 LinearMap.id
  | (2,true) => LinearMap.prod 0 LinearMap.id
  | (1,false) => LinearMap.prod 0 LinearMap.id
  | (2,false) => LinearMap.prod 0 LinearMap.id

theorem linearLabel_apply (t : Slot) (d : D p (Wide r p J) (kind t)) :
    linearLabel r p J t d = label r p J t d := by
  rcases t with ⟨i,b⟩
  fin_cases i <;> cases b <;> rfl

variable {r p J} {k : ℕ} {O : Type}
    (σ : J → Shape r) (P : Relators r J (H r p J)) (C : Lift.Laws (directionMap r p J))
    (B : Family r k O J) (ℓ : ℕ) {l : Filter ℕ}
    {R : Plan.Presentation.MatrixData ((concrete k p σ P C).pad B) p}
    {S : ∀ i, ((concrete k p σ P C).pad B i).Points p} {d : ℕ → ℝ}
    (hs : ((concrete k p σ P C).presentation B ℓ).Readout R l S d)
    (hc : phiC r p J ⊆ C)
    {h : ℝ} {T : Tower (phiMark r p J) h (fun i => Pt (S i).dim) l}
    (hT : Accurate σ P C B S T) (hcol : ColorTests σ P C B S T)
    {f : ℕ → ℕ} (hf : Tendsto f atTop l)
    (A : ∀ n, (T.S (f n)).Cell)
include hs hc hT hf

theorem track_label (t : Slot) (u : D p (Wide r p J) (kind t)) :
    Usual atTop (fun n (x : Cell T f A n) =>
      liftColor (S (f n)).dim (S (f n)).f
        (onPair (r:=r) (p:=p) (J:=J) T f A t.1 n ((fixed r p J).translation t u) x).val =
        rootColor σ P C B S (kind t) (f n) x.val (label r p J t u)) := by
  let g := (fixed r p J).translation t u
  let a := liftPair t.1 g
  have hz := full_zero B ℓ (directionMap r p J) σ P (required r p J ∪ C) hs
  have e := (raw_near _ B S hz t u).symm.trans
    (liftPair_close σ P C B ℓ hs hc t.1 g).symm
  have h₁ := local_word σ P C B hT hf A
    (.inr (.inl (kind t,label r p J t u))) a e
  have h₂ : Usual atTop (fun n (x : Cell T f A n) =>
      (onPair (r:=r) (p:=p) (J:=J) T f A t.1 n g x).val =
      rootSeq (concrete k p σ P C) B S (kind t) (label r p J t u) (f n) x.val) := h₁.symm
  exact h₂.mono fun n x e' => congrArg (liftColor (S (f n)).dim (S (f n)).f) e'

include hcol in
theorem goodInput :
    (fixed r p J).GoodInput (onPair (r:=r) (p:=p) (J:=J) T f A)
      (fun n x => liftColor (S (f n)).dim (S (f n)).f x.val) := by
  intro t
  have ht := Usual.all (I:=D p (Wide r p J) (kind t)) (F:=fun u n (x : Cell T f A n) =>
      liftColor (S (f n)).dim (S (f n)).f
        (onPair (r:=r) (p:=p) (J:=J) T f A t.1 n ((fixed r p J).translation t u) x).val =
      rootColor σ P C B S (kind t) (f n) x.val (label r p J t u))
    (track_label σ P C B ℓ hs hc hT hf A t)
  have hl := local_affine σ P C B hcol hf A (kind t)
  refine Usual.mono (B:=_) (E:=fun n (x : Cell T f A n) => AffineWord (fun u =>
    liftColor (S (f n)).dim (S (f n)).f
      (onPair (r:=r) (p:=p) (J:=J) T f A t.1 n ((fixed r p J).translation t u) x).val)) (ht.both hl) ?_
  rintro n x ⟨he,L,c,hL⟩
  refine ⟨L.comp (linearLabel r p J t),c,fun u => ?_⟩
  exact (he u).trans ((hL _).trans (congrArg (fun v => L v + c) (linearLabel_apply r p J t u).symm))

end LinearTest.Hon.FiniteImage
