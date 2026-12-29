import Advance.ControlActual

/-! Conjugation by an arbitrary fixed word of controls. The expanded
root word is fixed before choosing any readout or asymptotic sequence.
Only the elementary two-way substitution tests are used at this stage. -/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 320000
namespace LinearTest.Hon.Generate
open Test Words BitGame Lift Draw ChartsRecovery Parity Filter Atom Equiv Expand Decomp
open scoped Classical Topology
attribute [local irreducible] System.time

variable {r k p : ℕ} [Fact p.Prime] {J O : Type} [Fintype J]

variable (σ : J → Shape r) (P : Relators r J (H r p J))
    (C : Laws (directionMap r p J)) (B : Family r k O J) (ℓ : ℕ)
    {l : Filter ℕ} {R : Plan.Presentation.MatrixData ((concrete k p σ P C).pad B) p}
    {S : ∀ i, ((concrete k p σ P C).pad B i).Points p} {d : ℕ → ℝ}
    (hs : ((concrete k p σ P C).presentation B ℓ).Readout R l S d)

open OuterKit
include hs

theorem switchRoot_limit (z : Controls r × Bool) (j : Source r p J) :
    word (orient (read (X:=fun i => Pt (S i).dim) l (onRoots σ P C B S))) (switchRoot z j) =
      orient (read l (onControls σ P C B S)) z * read l (onRoots σ P C B S) j *
      (orient (read l (onControls σ P C B S)) z)⁻¹ := by
  let u := [(chartLabel (p:=p) (J:=J) z.1,!(!z.2)),(rootOf j,true),(chartLabel z.1,!z.2)]
  have h0 := fixed_rel σ P C B ℓ hs (u:=u) (v:=rename rootOf (switchRoot z j))
    (.inr (.inr (z.1,!z.2,j.1,j.2,j.2 none))) rfl
  simp only [rename_eval,onSymbols_root] at h0
  have he : word (orient (read (X:=fun i => Pt (S i).dim) l (onSymbols σ P C B S))) u =
      word (orient (read l (onRoots σ P C B S))) (switchRoot z j) := by
    rw [readWord,readWord,project_eq]
    exact h0
  rw [← he]
  rcases z with ⟨x,b⟩
  cases b <;>
    simp only [u,word,orient,OuterKit.read,Bool.not_false,Bool.not_true,
      Bool.false_eq_true,ite_true,ite_false,mul_one,onSymbols_root,onSymbols_chart,
      inv_inv,mul_assoc]

theorem switched_limit (w : W (Controls r)) (t : W (Source r p J)) :
    Near l (fun i => word (orient (onControls σ P C B S i)) w *
      word (orient (onRoots σ P C B S i)) t)
      (fun i => word (orient (onRoots σ P C B S i)) (switched w t) *
        word (orient (onControls σ P C B S i)) w) :=
  limit_conjugate switchRoot (switchRoot_limit σ P C B ℓ hs) _ _

variable (hc : phiC r p J ⊆ C)
    {h : ℝ} {T : Tower (phiMark r p J) h (fun i => Pt (S i).dim) l}
    (hπ : ∀ g, Near l (fun i => phiPerm σ P C B S i g) (fun i => (T.S i).π g))
    (hj : ∀ j, Near l (fun i => onRoots σ P C B S i j)
      (fun i => (T.S i).π (phiMark r p J j)))

include hc hπ hj

theorem phiWordConjugates (w : W (Controls r)) :
    T.Conjugates (fun i => word (orient (onControls σ P C B S i)) w) := by
  intro j
  let t := switched w [(j,true)]
  let g := PresentedGroup.mk (phiR r p J : Set (FreeGroup (Source r p J))) (FreeGroup.mk t)
  exact ⟨g,conj_transfer (U := fun i => word (orient (onControls σ P C B S i)) w)
    (w := fun i => word (orient (onRoots σ P C B S i)) t)
    (hj j) (hπ g) (phiPerm_word σ P C B ℓ hs hc t)
    (limit_letter switchRoot (switchRoot_limit σ P C B ℓ hs) w j)⟩

theorem phiWordNormalizes (w : W (Controls r)) :
    T.Normalizes (fun i => word (orient (onControls σ P C B S i)) w) := by
  refine ⟨phiWordConjugates σ P C B ℓ hs hc hπ hj w,?_⟩
  simpa only [inv_eval] using phiWordConjugates σ P C B ℓ hs hc hπ hj (Test.inv w)

end LinearTest.Hon.Generate
