import Recovery.TimeLabels

/-! # Multiplication-test output with explicit rejection and all three labels -/
namespace LinearTest.Time

abbrev Packet := Bool × Cell × Cell × Cell

variable {m : ℕ}

/-- Rejection ignores all three matrices. In particular, multiplication
is never delegated to this decoder. -/
def unpackPacket (x : Bus Packet m) : Option (Mat m × Mat m × Mat m) :=
  if low (fun k => (x k).1)
  then some (matrix (fun k => (x k).2.1), matrix (fun k => (x k).2.2.1),
    matrix (fun k => (x k).2.2.2))
  else none

def joined (u v : Option (Mat m)) :=
  u.bind fun h => v.map fun k => (h,k,h*k)

namespace Program
variable {A : Type} [Finite A]

def content (p : Program A (Bool × Cell)) : Program A Cell := p.seq (.table Prod.snd)

def packet (p q : Program A (Bool × Cell)) : Program A Packet :=
  let flag := (p.both q).seq (.table fun z => z.1.1 && z.2.1)
  flag.both (p.content.both (q.content.both (p.content.matMul q.content)))

theorem packet_ok (hm : 0 < m) (p q : Program A (Bool × Cell)) (x : Bus A m) :
    unpackPacket ((packet p q).eval m x) =
      joined (reported (p.eval m x)) (reported (q.eval m x)) := by
  change (if low (fun i => (p.eval m x i).1 && (q.eval m x i).1)
    then some (matrix (p.content.eval m x),matrix (q.content.eval m x),
      matrix ((p.content.matMul q.content).eval m x)) else none) = _
  rw [eval_matMul]
  simp only [joined,reported,low,dif_pos hm]
  cases (p.eval m x ⟨0,hm⟩).1 <;> cases (q.eval m x ⟨0,hm⟩).1 <;> rfl

def accept (p : Program A Cell) : Program A (Bool × Cell) := (Program.table fun _ => true).both p

theorem accept_ok (hm : 0 < m) (p : Program A Cell) (x : Bus A m) :
    reported (p.accept.eval m x) = some (matrix (p.eval m x)) := by
  change (if low (fun _ : Fin m => true) then some (matrix (p.eval m x)) else none) = _
  rw [low,dif_pos hm]
  rfl

end Program

variable {A B : Type}

def zip (x : Bus A m) (y : Bus B m) : Bus (A × B) m := fun k => (x k,y k)

def pairProgram : Program (Cell × Cell) Packet :=
  Program.packet ((Program.table Prod.fst).seq drawProgram) ((Program.table Prod.snd).seq drawProgram)

def powerProgram : Program (Bool × Cell) Packet :=
  Program.packet (Program.cyclic (.table Prod.fst)).accept ((Program.table Prod.snd).seq drawProgram)

def fixedProgram (b : Digits 4) : Program Cell Packet :=
  Program.packet (Program.anchorLabel b).accept drawProgram

theorem pair_packet (hm : 0 < m) (a b : Digits (9*m)) :
    unpackPacket (pairProgram.eval m (zip (lanes m a) (lanes m b))) =
      joined ((Draw.draw a).map (fun g => g.val)) ((Draw.draw b).map (fun g => g.val)) := by
  rw [pairProgram,Program.packet_ok hm,← draw_result hm,← draw_result hm]
  rfl

theorem power_packet (hm : 0 < m) (a : Digits m) (b : Digits (9*m)) :
    unpackPacket (powerProgram.eval m (zip a (lanes m b))) =
      joined (some (Draw.generator m ^ (Flat.bitsEquiv m a).val).val)
        ((Draw.draw b).map (fun g => g.val)) := by
  rw [powerProgram,Program.packet_ok hm,Program.accept_ok hm,← Program.power_ok,← draw_result hm]
  rfl

theorem fixed_packet (hm : 0 < m) (a : Digits 4) (b : Digits (9*m)) :
    unpackPacket ((fixedProgram a).eval m (lanes m b)) =
      joined (some (Draw.reduction m (Draw.choose a)).val)
        ((Draw.draw b).map (fun g => g.val)) := by
  rw [fixedProgram,Program.packet_ok hm,Program.accept_ok hm,Program.anchor_ok,draw_result hm]

end LinearTest.Time
