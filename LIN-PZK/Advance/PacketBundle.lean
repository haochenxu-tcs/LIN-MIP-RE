import Advance.PacketFrame
import Advance.TransCutRank
/-! Assemble the positive-signal family over a **common** original point set.
Use one copy per old point and take frames only after regrouping. All
bounds hold independently of the remaining choices of arrows and address
labels. -/
noncomputable section
namespace LinearTest.Hon.FiniteImage
open Draw Draw.Plan Finset Filter Atom ChartsRecovery BitGame Expand Expand.Stage Equiv
open scoped Classical Topology BigOperators
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 530000
variable {r k p : ℕ} {O J I G : Type} [Fact p.Prime] [Fintype I] [Fintype J]
    {P : Plan r k O} {S : P.Points p} {a : I → G} {h : ℝ} {s : Stage a h (Pt S.dim)}
    {V : J → Perm (Pt S.dim)} {α c t : ℝ}

structure Bundle (S : P.Points p) (s : Stage a h (Pt S.dim))
    (V : J → Perm (Pt S.dim)) (α c t : ℝ) where
  total : 1/288 ≤ Cut.signalTotal s (liftColor S.dim S.f) α
  K : Cut.Signal s (liftColor S.dim S.f) α → Packet J (Pt S.dim) p
  ok : ∀ i, (K i).Good i.val.val (liftColor S.dim S.f) V c t

namespace Bundle
variable (D : Bundle S s V α c t)

abbrev sizes (i : Cut.Signal s (liftColor S.dim S.f) α) : ℕ :=
  Cut.signalSize s (liftColor S.dim S.f) α i

abbrev cnt (j : Packet.Sorts D.K) := Packet.Copies D.K (sizes (s := s) (α := α)) j

abbrev part (j : Packet.Sorts D.K) := Packet.inFrame D.K (sizes (s := s) (α := α)) j

abbrev wgt := Regroup.weight (Packet.rank D.K) (sizes (s := s) (α := α))

theorem live (j : Packet.Sorts D.K) : Nonempty (D.cnt j) :=
  Regroup.x_nonempty _ _ (Cut.signal_size_pos _ _ _) j

theorem sum : ∑ j, D.wgt j = 1 := by
  haveI := Cut.signal_nonempty _ _ _ D.total
  exact Regroup.weight_sum _ _ (Cut.signal_size_pos _ _ _)

theorem coverage : MixtureCoverage D.wgt D.part 2304 :=
  Cut.signal_rank_mixture _ _ _ D.total (Packet.rank D.K) D.part
    (fun j x z => by
      refine le_trans ?_ ((D.ok x.1.val).cover z)
      refine expect_le_expect fun i _ => ?_
      by_cases he : (D.K x.1.val).patch.link i = z <;> simp [part,Packet.inFrame,he])

structure Wiring where
  moves : ∀ j, Ground r → Perm (D.cnt j)
  address : ∀ j, P.J × Residue P.m → D.cnt j → Packet.Model D.K j
  routes : ∀ j, Links (D.part j)

def geometry (W : D.Wiring) : Geometry S where
  I := Packet.Sorts D.K
  X := D.cnt
  B := Packet.Model D.K
  nx := D.live
  mass := D.wgt
  patch := D.part
  perm := W.moves
  lab := W.address
  links := W.routes

theorem initial : Nonempty D.Wiring := by
  exact ⟨fun _ _ => 1,fun _ _ _ => 1,fun _ _ y _ => ⟨0,(D.ok y.1.val).size⟩⟩

theorem valid (W : D.Wiring) : (D.geometry W).Valid c 2304 :=
  ⟨fun _ => Regroup.weight_nonneg ..,D.sum,fun j => (D.ok (Packet.rep D.K j)).square,
    D.coverage,fun _ x => (D.ok x.1.val).size,fun _ x => (D.ok x.1.val).distance,
    fun j x => Packet.invariant _ _ j x (D.ok x.1.val).inv,
    fun _ x => (D.ok x.1.val).minimum,fun _ x => (D.ok x.1.val).member,
    fun _ x => (D.ok x.1.val).signal⟩

end Bundle
end LinearTest.Hon.FiniteImage
