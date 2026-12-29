import Advance.QuotStep
/-! Approximate pair actions on every retained expanding component.
The extra pair and overlap relations are transported from readout tests,
not imposed as equations in the finite Kazhdan presentation. -/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 180000
namespace LinearTest.Hon.FiniteImage
open Draw Test Words BitGame ChartsRecovery Parity Filter Atom Panel Generate Equiv
open Expand Decomp ExpanderMass Pruning
open scoped Classical Topology
attribute [local irreducible] System.time

variable {r k p : ℕ} [Fact p.Prime] {J O : Type} [Fintype J]
    {l : Filter ℕ} {h : ℝ}

variable (σ : J → Shape r) (P : Relators r J (H r p J)) (C : Lift.Laws (directionMap r p J))
    (B : Family r k O J) (ℓ : ℕ)
    {R : Plan.Presentation.MatrixData ((concrete k p σ P C).pad B) p}
    {S : ∀ i, ((concrete k p σ P C).pad B i).Points p} {d : ℕ → ℝ}
    (hs : ((concrete k p σ P C).presentation B ℓ).Readout R l S d)
    (hc : phiC r p J ⊆ C)
    {T : Tower (phiMark r p J) h (fun i => Pt (S i).dim) l}
    (hT : Accurate σ P C B S T) {f : ℕ → ℕ} (hf : Tendsto f atTop l)
    (A : ∀ n, (T.S (f n)).Cell)
include hs hc hT hf

theorem onPair_acts (i : Three) :
    acts (X:=Cell T f A) atTop (onPair (r:=r) (p:=p) (J:=J) T f A i) := by
  intro x y
  have e : Panel.Close l
      (fun n => phiPerm σ P C B S n (liftPair i x) * phiPerm σ P C B S n (liftPair i y))
      (fun n => phiPerm σ P C B S n (liftPair i x * liftPair i y)) :=
    phiPerm_mul σ P C B ℓ hs hc (liftPair i x) (liftPair i y)
  have m : Panel.Close l
      (fun n => run (concrete k p σ P C) B S i n x * run (concrete k p σ P C) B S i n y)
      (fun n => run (concrete k p σ P C) B S i n (x*y)) :=
    raw_acts B σ P C ℓ hs i x y
  have a := liftPair_close σ P C B ℓ hs hc i
  have eq := e.symm.trans (((a x).mul (a y)).trans (m.trans (a (x*y)).symm))
  have c := (Accurate.retains σ P C B hT).close (A:=A) (g:=liftPair i x * liftPair i y)
    (k:=liftPair i (x*y)) hf eq
  exact (onCell_acts T f A hf (liftPair i x) (liftPair i y)).trans c

theorem onPair_common : (fixed r p J).Common (onPair (r:=r) (p:=p) (J:=J) T f A) := by
  intro t x
  let D := fixed r p J
  let u := PanelRepair.Atlas.exchange t
  have m := raw_shared (concrete k p σ P C) B S (local_groups σ P C B ℓ hs).2.2.1 t x
  have a := liftPair_close σ P C B ℓ hs hc
  have e := (a u.1 (D.right t x)).trans (m.trans (a t.1 (D.left t x)).symm)
  have ee := (Accurate.retains σ P C B hT).close (A:=A)
    (g:=liftPair u.1 (D.right t x)) (k:=liftPair t.1 (D.left t x)) hf e
  have eq : (D.quotient u.1).perm (D.right t x) = (D.quotient t.1).perm (D.left t x) :=
    Equiv.ext (auxiliary_agrees r p J t x)
  have hh := diagonal_close ee ((D.quotient t.1).perm (D.left t x))
  change Panel.Close atTop (fun n => prodCongr (onPair (r:=r) (p:=p) (J:=J) T f A u.1 n (D.right t x))
    ((D.quotient u.1).perm (D.right t x))) (fun n => prodCongr (onPair (r:=r) (p:=p) (J:=J) T f A t.1 n (D.left t x))
    ((D.quotient t.1).perm (D.left t x)))
  rw [eq]
  exact hh

theorem onPair_generator (z : Source r p J) :
    let t := genSlot z
    Panel.Close atTop (fun n => onPair (r:=r) (p:=p) (J:=J) T f A t.1.1 n ((fixed r p J).translation t.1 t.2))
      (fun n => onCell T f A n (phiMark r p J z)) := by
  intro t
  have e : Panel.Close l (fun n => phiPerm σ P C B S n (phiMark r p J z))
      (fun n => onRoots σ P C B S n z) := phiPerm_gen σ P C B ℓ hs hc z
  let x := (fixed r p J).translation t.1 t.2
  have eq := (liftPair_close σ P C B ℓ hs hc t.1.1 x).trans
    ((genSlot_close σ P C B ℓ hs z).trans e.symm)
  exact (Accurate.retains σ P C B hT).close (A:=A)
    (g:=liftPair t.1.1 x) (k:=phiMark r p J z) hf eq

theorem onPair_words (z : Source r p J) :
    Tendsto (fun n => density {x : Cell T f A n × Q r p J |
      PanelEdits.evaluate ((fixed r p J).read (onPair (r:=r) (p:=p) (J:=J) T f A)) [genSlot z] n x ≠
        (onCell T f A n (phiMark r p J z) x.1, shift z x.2)}) atTop (𝓝 0) := by
  let t := genSlot z
  have e := diagonal_close (onPair_generator σ P C B ℓ hs hc hT hf A z) (shift z)
  have he : ∀ n, (fixed r p J).read (onPair (r:=r) (p:=p) (J:=J) T f A) n t =
      prodCongr (onPair (r:=r) (p:=p) (J:=J) T f A t.1.1 n ((fixed r p J).translation t.1 t.2)) (shift z) := by
    intro n
    exact congrArg (prodCongr (onPair (r:=r) (p:=p) (J:=J) T f A t.1.1 n ((fixed r p J).translation t.1 t.2)))
      (genSlot_shift z)
  simp only [PanelEdits.evaluate,List.map_singleton,List.prod_singleton]
  change Tendsto (fun n => density {x : Cell T f A n × Q r p J |
    (fixed r p J).read (onPair (r:=r) (p:=p) (J:=J) T f A) n t x ≠ _}) _ _
  simp_rw [he]
  exact e

end LinearTest.Hon.FiniteImage
