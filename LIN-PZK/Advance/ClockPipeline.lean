import Advance.ClockConvert

/-! Uniform pipeline on raw code bits and independent private coins.
Only the first column carries the extra constant number of coins.
All columns carry fresh samples of the 39 variable-length tracks. -/
noncomputable section
set_option synthInstance.maxSize 12288
set_option maxHeartbeats 2500000
namespace LinearTest.Time.Clock
open Parity Names Encode

variable {t k m n L b s : ℕ} {I : Type} [Fintype I]

abbrev Random (m t k s b : ℕ) := Private t k s b × Bus Track m

def start (d : Digits m) (z : Random m t k s b) : Bus (Input t k s b) m :=
  fun i => (d i,z.2 i,if i.val = 0 then z.1 else default)

variable (p : ℕ) [Fact p.Prime]

abbrev Original (m t k b : ℕ) := Fields (span p (Runtime.width m t k)) b × Digits 2

def deal (m t k b : ℕ) : Original p m t k b ≃ Random m t k (slots p) b :=
  (Equiv.prodCongr (ordered p b (Runtime.width m t k)) (Equiv.refl _)).trans
    (coins m t k (slots p) b)

abbrev Trials (t k b : ℕ) := Σ i : ℕ, Original p (i.log2+1) t k b

def supply (t k b : ℕ) : Source (Trials p t k b) (Input t k (slots p) b) where
  len z := z.1.log2+1
  pos _ := Nat.succ_pos _
  input z := start (Structural.digits z.1) (deal p _ t k b z.2)

def headData (z : Trials p t k b) : Private t k (slots p) b := (deal p _ t k b z.2).1
def tracks (z : Trials p t k b) := (deal p _ t k b z.2).2

def wordCoin (z : Trials p t k b) : Bits (Runtime.width (z.1.log2+1) t k) :=
  (separate _ _ (orderTape p _ z.2.1.1)).2.1

theorem head_wire (t k b : ℕ) :
    Wired (supply p t k b) (fun z _ => headData p z) := by
  apply (((Wired.start (supply p t k b)).map (·.2.2)).first).congr
  intros; rfl

theorem track_wire (t k b : ℕ) :
    Wired (supply p t k b) (fun z => tracks p z) :=
  (Wired.start (supply p t k b)).map (·.2.1)

theorem coin_wire (t k b : ℕ) :
    Wired (supply p t k b) (fun z i => ((route _ t k (wordCoin p z)).1,
      (route _ t k (wordCoin p z)).2 i)) :=
  ((head_wire p t k b).map (·.1.2.2)).both (track_wire p t k b)

abbrev OutCol (t k L b : ℕ) (I : Type) :=
  Msg (NameCol t k (slots p)) (VarSym (I ⊕ Cell) (NameCol t k (slots p)) p k L) b

variable (b : ℕ) (name : Draw.Gamma → I) (v : Bits t → Test I)
    (hv : ∀ z, Test.Bounded k L (v z))
    (f : ∀ i : ℕ, Draw.Parameters (i.log2+1) t → Bits k → Runtime.Arithmetic I (i.log2+1) k L)
    (j : I)

def render (z : Trials p t k b) (i : Fin (z.1.log2+1)) : OutCol p t k L b I :=
  let a := headData p z
  emitCol p (a.1,tracks p z i) (.inl j : I ⊕ Cell)
    (Runtime.pack k L (Runtime.showAt (Nat.succ_pos _) i.val
      (Runtime.build name v hv (f z.1) (wordCoin p z)))) a.2.1 a.2.2

theorem render_wire
    (hf : ∀ u : ∀ z : Trials p t k b, RestCtl t k × Bus (Bool × Bool) (z.1.log2+1),
      Wired (supply p t k b) (fun z i => ((u z).1,(u z).2 i)) →
      Wired (supply p t k b) (fun z => (f z.1 (joinRest (u z)) (u z).1.2.2.2).1)) :
    Wired (supply p t k b) (render p b name v hv f j) := by
  letI := finite_box (I ⊕ Cell) k L
  have h := build_wire (supply p t k b) name v hv (fun z => f z.1) hf (wordCoin p)
    (coin_wire p t k b)
  exact ((head_wire p t k b).both (track_wire p t k b)).zipWith h
    (fun a z => emitCol p (a.1.1,a.2) (.inl j : I ⊕ Cell) z a.1.2.1 a.1.2.2)

end LinearTest.Time.Clock
