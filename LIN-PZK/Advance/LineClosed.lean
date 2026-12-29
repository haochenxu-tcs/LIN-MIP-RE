import Advance.LineAlgebra
import Advance.LineArrows

/-! # The shift algebra is adjoint-closed, and abelian for abelian actions. -/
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

variable {A : I → Type} [∀ i, Fintype (A i)] [DecidableEq Z]
    {M N : Matrix Z Z ℂ}

theorem InShifts.adjoint [∀ i, Group (A i)] {P : ∀ i, Free (A i) (X i)}
    (he : Halo.Separate e) (h : InShifts e P M) : InShifts e P Mᴴ := by
  constructor
  · intro i
    obtain ⟨c,hc⟩ := h.1 i
    refine ⟨fun a => star (c a⁻¹),?_⟩
    have ha := congrArg conjTranspose (h.column he i hc)
    rw [conjTranspose_mul,conjTranspose_mul,shift_star] at ha
    exact ha
  · obtain ⟨s,hs⟩ := h.2
    refine ⟨star s,fun x hx y => ?_⟩
    rw [conjTranspose_apply,h.halo hs x hx y]
    by_cases heq : x = y
    · simp [heq]
    · simp [heq,Ne.symm heq]

theorem InShifts.comm [∀ i, CommGroup (A i)] {P : ∀ i, Free (A i) (X i)}
    (h : InShifts e P M) (g : InShifts e P N) : Commute M N := by
  change M*N=N*M
  apply all_rows e
  · intro i
    obtain ⟨c,hc⟩ := h.1 i
    obtain ⟨d,hd⟩ := g.1 i
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc (pointColumns (e i))ᴴ,hc,hd,
      Matrix.mul_assoc,Matrix.mul_assoc (shiftCombination (P i).act d),hc,hd,
      ← Matrix.mul_assoc,← Matrix.mul_assoc (shiftCombination (P i).act d),shift_comm]
  · intro x hx y
    obtain ⟨s,hs⟩ := h.2
    obtain ⟨t,ht⟩ := g.2
    simp [Matrix.mul_apply,hs _ hx,ht _ hx,ite_mul,mul_comm,mul_ite]

theorem shiftAlgebra_closed [∀ i, Group (A i)] (he : Halo.Separate e)
    (P : ∀ i, Free (A i) (X i)) :
    ∀ M ∈ shiftAlgebra e P, Mᴴ ∈ shiftAlgebra e P :=
  fun _ hm => InShifts.adjoint he hm

theorem shiftAlgebra_abelian [∀ i, CommGroup (A i)] (e : ∀ i, X i ↪ Z)
    (P : ∀ i, Free (A i) (X i)) :
    ∀ M ∈ shiftAlgebra e P, ∀ N ∈ shiftAlgebra e P, Commute M N :=
  fun _ hm _ hn => InShifts.comm hm hn

end LinearTest.Path
