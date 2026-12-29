import InputPlan
import Recovery.TimeHon

/-!
## Restriction to the fixed structural alphabet

The reference structural machinery is indexed by a plan, even when the
arithmetic port count is zero. Here its plan has no probes. Actual probes
on the external group remain separate throughout.
-/
noncomputable section
namespace PZK.Input.Index.Dummy
open LinearTest ChartsRecovery Table8
open scoped Classical
local instance : Fintype template.Token := template.finite_token
set_option synthInstance.maxSize 8192

abbrev J := IndexedTape.Key Key

def style (j : J) : Style := Sum.elim (fun _ => Carry.probeStyle) template.style j.1

def shapes (j : J) : Shape 8 := layout (style j)

def empty (w : Instance) : Draw.Plan 8 0 Style where
  m := Address.level w.m + 1
  t := 0
  pos := Nat.succ_pos _
  E := 0
  J := J
  H := Unit
  ty j := style j.1
  step _ := Fin.elim0
  key _ := Fin.elim0
  site _ := Fin.elim0
  accept _ _ := true

def book (w : ℕ → Instance) : Hon.Family 8 0 Style J where
  plan i := empty (w i)
  e _ := Equiv.refl _
  zero _ := rfl

def incl {H : Type} (w : Instance) :
    BitGame.Name (Draw.Ground 8) J H → IndexedTape.Letter Key (Group w) H :=
  Option.map (Sum.map Sum.inl id)

def embed {H : Type} (w : Instance) :
    Draw.Label (BitGame.Name (Draw.Ground 8) J H) (Address.level w.m+1) →
      IndexedTape.Letter Key (Group w) H :=
  Sum.elim (incl w) (fun g => some (.inl (.inr g)))

def read {H : Type} (w : Instance) :
    IndexedTape.Letter Key (Group w) H →
    Draw.Label (BitGame.Name (Draw.Ground 8) J H) (Address.level w.m+1)
  | none => .inl none
  | some (.inl (.inl g)) => .inl (some (.inl g))
  | some (.inl (.inr g)) => .inr g
  | some (.inr a) => .inl (some (.inr a))

def alphabet (H : Type) (w : Instance) :
    Draw.Label (BitGame.Name (Draw.Ground 8) J H) (Address.level w.m+1) ≃
      IndexedTape.Letter Key (Group w) H where
  toFun := embed w
  invFun := read w
  left_inv := by rintro ((_ | (_ | _)) | _) <;> rfl
  right_inv := by rintro (_ | ((_ | _) | _)) <;> rfl

end PZK.Input.Index.Dummy
