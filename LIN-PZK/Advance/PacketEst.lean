import Advance.PacketBundle
/-! Repair, native transport and shift separation survive the change
to a common model on each rank. -/
noncomputable section
namespace LinearTest.Hon.FiniteImage
open Draw Draw.Plan Finset Filter Atom ChartsRecovery BitGame Expand Expand.Stage Equiv
open scoped Classical Topology BigOperators
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 530000
variable {r k p : ℕ} {O J I G : Type} [Fact p.Prime] [Fintype I] [Fintype J]
    {P : Plan r k O} {S : P.Points p} {a : I → G} {h : ℝ} {s : Stage a h (Pt S.dim)}
    {V : J → Perm (Pt S.dim)} {α c t : ℝ}

namespace Bundle
variable (D : Bundle S s V α c t)

theorem repair_le (W : D.Wiring) : (D.geometry W).repairError ≤ t := by
  have he : ∀ j, repairMean (D.part j) S.f ≤ t := by
    intro j
    letI := D.live j
    exact expect_le univ_nonempty fun x _ => (D.ok x.1.val).color
  change ∑ j, D.wgt j * repairMean (D.part j) S.f ≤ t
  calc
    _ ≤ ∑ j, D.wgt j * t := sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (he i) (Regroup.weight_nonneg ..)
    _ = t := by rw [← sum_mul,D.sum,one_mul]

theorem repair_nn (W : D.Wiring) : 0 ≤ (D.geometry W).repairError := by
  change 0 ≤ ∑ j, D.wgt j * repairMean (D.part j) S.f
  exact sum_nonneg fun _ _ => mul_nonneg (Regroup.weight_nonneg ..)
    (expect_nonneg fun _ _ => by unfold repair; positivity)

abbrev nativeLabel (j : Packet.Sorts D.K) (x : D.cnt j) (b : J) :=
  Packet.names D.K (sizes (s:=s) (α:=α)) j x b

theorem native_bound (j : Packet.Sorts D.K) (x : D.cnt j) (b : J) :
    (Framing.native (D.part j x) (V b) (D.nativeLabel j x b):ℝ) / (D.part j x).size ≤ t :=
  (Packet.native_eq _ _ j x b V (D.ok (Packet.rep D.K j)).square).trans_le
    ((D.ok x.1.val).bits b)

theorem overlap_bound (j : Packet.Sorts D.K) (x : D.cnt j) :
    (Framing.overlap (D.part j x):ℝ) / (D.part j x).size ≤ t := by
  have he : Framing.overlap (D.part j x) ≤ Framing.overlap (D.K x.1.val).patch := by
    unfold Framing.overlap
    let e := Packet.frame D.K j x.1
    refine Finset.sup_le fun a _ => Finset.sup_le fun b _ => ?_
    refine le_trans ?_ (le_sup (s:=univ) (f:=fun y => univ.sup fun z =>
      if y = z then 0 else (D.K x.1.val).patch.size - Character.ham
        ((D.K x.1.val).patch.link ∘ (D.K x.1.val).patch.τ y⁻¹)
        ((D.K x.1.val).patch.link ∘ (D.K x.1.val).patch.τ z⁻¹)) (mem_univ (e.symm a)))
    refine le_trans ?_ (le_sup (s:=univ) (f:=fun z =>
      if e.symm a = z then 0 else (D.K x.1.val).patch.size - Character.ham
        ((D.K x.1.val).patch.link ∘ (D.K x.1.val).patch.τ (e.symm a)⁻¹)
        ((D.K x.1.val).patch.link ∘ (D.K x.1.val).patch.τ z⁻¹)) (mem_univ (e.symm b)))
    simp [part, Packet.inFrame,e]
  have hr := div_le_div_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr he)
    (show (0:ℝ) ≤ (D.part j x).size from Nat.cast_nonneg _)
  exact hr.trans (D.ok x.1.val).separate

end Bundle
end LinearTest.Hon.FiniteImage
