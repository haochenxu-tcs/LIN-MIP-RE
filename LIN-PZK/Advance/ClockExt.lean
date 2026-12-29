import Advance.ClockTape
import Advance.ClockWire

/-! Computing the exterior generator branch and its rejection flag.
Programs for the sixteen possible fixed generators can run in parallel.
-/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000
namespace LinearTest.Time.Clock
open Parity

abbrev Piece := Bool × Packet
abbrev Pieces := Piece × Piece × Piece × Cell

variable {m t k L : ℕ} {I : Type}
  {X A : Type} [Finite A] (s : Source X A)

def receive (x : Bus Packet m) (i : Fin m) : Piece :=
  ((x ⟨0, (Nat.zero_le i.val).trans_lt i.isLt⟩).1, x i)

def packets (v : ExtCtl × Bus ExtTrack m) (i : Fin m) : Pieces :=
  (receive (pairProgram.eval _ (fun j => (v.2 j).1)) i,
   receive (powerProgram.eval _ (fun j => (v.2 j).2.1)) i,
   receive ((fixedProgram v.1.2.2.2.1).eval _ (fun j => (v.2 j).2.2)) i,
   (Program.anchorLabel v.1.2.2.2.2).eval m (fun _ => ()) i)

def unpack (v : Piece) : Test (I ⊕ Cell) :=
  if v.1 then .raw [(.inr v.2.2.1,true),(.inr v.2.2.2.1,true),(.inr v.2.2.2.2,false)]
  else .raw []

def choose (name : Draw.Gamma → I) (v : ExtCtl) (z : Pieces) : Test (I ⊕ Cell) :=
  if v.1 then
    if v.2.1 then unpack z.1 else unpack z.2.1
  else
    if v.2.2.1 then unpack z.2.2.1
    else .raw [(.inl (name (Draw.choose v.2.2.2.2)),true),(.inr z.2.2.2,false)]

theorem mul_view {B : Type} (p : Program B Packet) (x : Bus B m) (j : Fin m) :
    External.showAt (I:=I) j.val (External.mul p x).1 = unpack (receive (p.eval m x) j) := by
  have hm := (Nat.zero_le j.val).trans_lt j.isLt
  simp only [External.showAt,External.mul,Program.execute_spec,Program.buffer_eq,
    External.atColumn,dif_pos j.isLt,low,dif_pos hm,receive,unpack]

theorem anchor_view (name : Draw.Gamma → I) (w : Bits 4) (j : Fin m) :
    External.showAt j.val (External.anchor name m w).1 =
      Test.raw [(.inl (name (Draw.choose w)),true),
        (.inr ((Program.anchorLabel w).eval m (fun _ => ()) j),false)] := by
  simp only [External.showAt,External.anchor,Program.execute_spec,Program.buffer_eq,
    External.atColumn,dif_pos j.isLt]

def operate (name : Draw.Gamma → I) (v : ExtCtl × Bus ExtTrack m) : External.Result I m :=
  if v.1.1 then
    if v.1.2.1 then External.mul pairProgram (fun j => (v.2 j).1)
    else External.mul powerProgram (fun j => (v.2 j).2.1)
  else
    if v.1.2.2.1 then External.mul (fixedProgram v.1.2.2.2.1) (fun j => (v.2 j).2.2)
    else External.anchor name m v.1.2.2.2.2

theorem operate_view (name : Draw.Gamma → I) (v : ExtCtl × Bus ExtTrack m) (i : Fin m) :
    External.showAt i.val (operate name v).1 = choose name v.1 (packets v i) := by
  unfold operate choose
  split <;> split
  · exact mul_view _ _ _
  · exact mul_view _ _ _
  · exact mul_view _ _ _
  · exact anchor_view _ _ _

theorem choice_view (name : Draw.Gamma → I) (z : Bits (Draw.length m)) (i : Fin m) :
    External.showAt i.val (External.execute name m z).1 =
      choose name (ext m z).1 (packets (ext m z) i) :=
  operate_view name (ext m z) i

omit [Finite A] in
theorem receive_wire {f : ∀ x, Bus Packet (s.len x)} (h : Wired s f) :
    Wired s (fun x i => receive (f x) i) :=
  (h.first.map Prod.fst).both h

theorem packets_wire (z : ∀ x, ExtCtl × Bus ExtTrack (s.len x))
    (h : Wired s (fun x i => ((z x).1,(z x).2 i))) :
    Wired s (fun x => packets (z x)) := by
  have h1 := (h.map (fun v => v.2.1)).run pairProgram
  have h2 := (h.map (fun v => v.2.2.1)).run powerProgram
  have h3 (w : Bits 4) := (h.map (fun v => v.2.2.2)).run (fixedProgram w)
  have h4 (w : Bits 4) := (h.map (fun _ => ())).run (Program.anchorLabel w)
  have ha := Wired.switch h3 (h.map (fun v => v.1.2.2.2.1))
  have hb := Wired.switch h4 (h.map (fun v => v.1.2.2.2.2))
  exact (receive_wire s h1).both ((receive_wire s h2).both ((receive_wire s ha).both hb))

theorem ext_wire [Fintype I] (name : Draw.Gamma → I) (k L : ℕ)
    (z : ∀ x, Bits (Draw.length (s.len x)))
    (h : Wired s (fun x i => ((ext _ (z x)).1,(ext _ (z x)).2 i))) :
    Wired s (fun x i =>
      Runtime.pack k L (External.showAt i.val (External.execute name (s.len x) (z x)).1)) := by
  letI := Encode.finite_box (I ⊕ Cell) k L
  apply ((h.map Prod.fst).zipWith (packets_wire s (fun x => ext _ (z x)) h)
    (fun r u => Runtime.pack k L (choose name r u))).congr
  intros
  rw [choice_view]

end LinearTest.Time.Clock
