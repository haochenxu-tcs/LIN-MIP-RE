import Recovery.TimeWorld

/-! # Buffered computation of all columns in the external block

The packet is computed once. A decoder only tests the flag, reads a
column (or pads it with zeros), and adds fixed tags and orientations.
In particular it never constructs a ZMod or a matrix group element.
-/
noncomputable section
namespace LinearTest.Time.External
open Parity

variable {I A B : Type} {m a b : ℕ}

def atColumn (x : Bus Cell m) (d : ℕ) : Cell :=
  if h : d < m then x ⟨d,h⟩ else fun _ _ => false

theorem column_ok (x : Bus Cell m) (d : ℕ) :
    atColumn x d = plane (matrix x) d := by
  by_cases h : d < m
  · rw [atColumn,dif_pos h]
    exact (plane_matrix x ⟨d,h⟩).symm
  · rw [Probe.plane_zero (le_of_not_gt h),atColumn,dif_neg h]

abbrev Data (I : Type) (m : ℕ) := Bus Packet m ⊕ (I × Bus Cell m)
abbrev Result (I : Type) (m : ℕ) := Data I m × ℕ

def mul (p : Program A Packet) (x : Bus A m) : Result I m :=
  let y := p.execute m x
  (.inl (Program.contents y.1),y.2)

def anchor (name : Draw.Gamma → I) (m : ℕ) (w : Bits 4) : Result I m :=
  let y := (Program.anchorLabel w).execute m (fun _ => ())
  (.inr (name (Draw.choose w),Program.contents y.1),y.2)

def showAt (d : ℕ) : Data I m → Test (I ⊕ Cell)
  | .inl x =>
    if low (fun i => (x i).1) then .raw [
      (.inr (atColumn (fun i => (x i).2.1) d),true),
      (.inr (atColumn (fun i => (x i).2.2.1) d),true),
      (.inr (atColumn (fun i => (x i).2.2.2) d),false)]
    else .raw []
  | .inr (i,x) => .raw [(.inl i,true),(.inr (atColumn x d),false)]

theorem mul_ok (p : Program A Packet) (x : Bus A m) (name : Draw.Gamma → I) (d : ℕ) :
    showAt d (mul p x).1 =
      Encode.translate (Probe.externalColumn name d) (raw (unpackPacket (p.eval m x))) := by
  simp only [mul,Program.execute_spec,Program.buffer_eq,showAt,unpackPacket,column_ok]
  split <;> rfl

theorem anchor_ok (name : Draw.Gamma → I) (d : ℕ) (w : Bits 4) :
    showAt d (anchor name m w).1 =
      Encode.translate (Probe.externalColumn name d) (branchAnchor (m:=m) w) := by
  simp only [anchor,Program.execute_spec,Program.buffer_eq,showAt,column_ok]
  rfl

def splitFields (u : Bits a → Bits b → A) (z : Bits (a+b)) : A :=
  u (Draw.divide a b z).1 (Draw.divide a b z).2

def select (u : Bits a → A) (v : Bits b → A) (z : Bits (a+b+1)) : A :=
  let q := Draw.flip (a+b) z
  if q.1 then u (Draw.divide a b q.2).1 else v (Draw.divide a b q.2).2

theorem select_map (f : A → Test B) (u : Bits a → A) (v : Bits b → A) (z : Bits (a+b+1)) :
    f (select u v z) = Draw.mix (f ∘ u) (f ∘ v) z := by
  simp only [select,Draw.mix,Function.comp_apply]
  split <;> rfl

def execute (name : Draw.Gamma → I) (m : ℕ) : Bits (Draw.length m) → Result I m :=
  select (select
    (splitFields fun x y => mul pairProgram (zip (lanes m x) (lanes m y)))
    (splitFields fun x y => mul powerProgram (zip x (lanes m y))))
    (select
      (splitFields fun x y => mul (fixedProgram x) (lanes m y))
      (anchor name m))

theorem execute_ok (name : Draw.Gamma → I) (d : ℕ) (z : Bits (Draw.length m)) :
    showAt d (execute name m z).1 =
      Encode.translate (Probe.externalColumn name d) (blockScan m z) := by
  unfold execute blockScan
  simp only [select,Draw.mix]
  split <;> split
  · exact mul_ok _ _ _ _
  · exact mul_ok _ _ _ _
  · exact mul_ok _ _ _ _
  · exact anchor_ok _ _ _

theorem elapsed (name : Draw.Gamma → I) (z : Bits (Draw.length m)) :
    ∃ b, (execute name m z).2 = work b m := by
  simp only [execute,select,splitFields]
  split <;> split
  · exact ⟨.inl false,by simp only [mul,Program.execute_spec];rfl⟩
  · exact ⟨.inl true,by simp only [mul,Program.execute_spec];rfl⟩
  · simp only [mul,Program.execute_spec]
    exact ⟨.inr (.inl _),rfl⟩
  · simp only [anchor,Program.execute_spec]
    exact ⟨.inr (.inr _),rfl⟩

theorem time_bound (name : Draw.Gamma → I) (z : Bits (Draw.length m)) :
    (execute name m z).2 ≤ maxCoeff * (m+1)^maxDegree := by
  obtain ⟨b,hb⟩ := elapsed name z
  rw [hb]
  exact block_time _ _

end LinearTest.Time.External
