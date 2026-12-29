import Advance.ControlAnchor
import Advance.ControlSubst

/-! External multiplication holds for the entire sequence of finite
groups. Every element of Γ acts via reduction, with no restriction to
a finite list of defining relations. -/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 220000
namespace LinearTest.Draw.Plan.Presentation
open Test Words Filter Atom Finset Parity Hon.Generate.OuterKit
open scoped Classical BigOperators Topology

variable {r k p L : ℕ} [Fact p.Prime] {O : Type} {P : ℕ → Plan r k O}
    (D : Presentation P L) {l : Filter ℕ} {R : MatrixData P p}
    {S : ∀ i, (P i).Points p} {d : ℕ → ℝ}
    (hs : D.Readout R l S d)

def externalSeq (S : ∀ i, (P i).Points p) (l : Filter ℕ) (x : ∀ i, GroupAt (P i).m) :=
  project l (fun i => (S i).external (x i))

include hs in
theorem external_mul (x y : ∀ i, GroupAt (P i).m) :
    externalSeq S l (x * y) = externalSeq S l x * externalSeq S l y := by
  unfold externalSeq
  rw [← map_mul,eq_comm,project_iff]
  have h := (hs.decay.pow 2).const_mul 45
  rw [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] at h
  refine squeeze_zero (fun i => Hamming.invariant.nonneg _ _) (fun i => ?_) h
  rw [← disagreement_d]
  exact hs.product i (x i) (y i)

def externalHom (hs : D.Readout R l S d) :
    (∀ i, GroupAt (P i).m) →* Limit (fun i => Pt (S i).dim) l where
  toFun := externalSeq S l
  map_mul' := external_mul D hs
  map_one' := by
    have h := external_mul D hs 1 1
    rw [one_mul] at h
    exact mul_left_cancel (h.symm.trans (mul_one _).symm)

def reduceAll (P : ℕ → Plan r k O) : Gamma →* (∀ i, GroupAt (P i).m) where
  toFun g i := reduction (P i).m g
  map_mul' _ _ := funext fun _ => map_mul _ _ _
  map_one' := funext fun _ => map_one _

def gammaHom (hs : D.Readout R l S d) : Gamma →* Limit (fun i => Pt (S i).dim) l :=
  (externalHom D hs).comp (reduceAll P)

theorem gamma_anchor (a : AnchorSet)
    (hu : ∀ i, D.u i (anchorWord (.inl (D.name i a.val))
      (.inr (reduction (P i).m a.val))) = true) :
    project l (fun i => (S i).native (D.name i a.val)) = gammaHom D hs a.val :=
  project_iff.mpr (anchor_limit D hs a hu)

end LinearTest.Draw.Plan.Presentation
