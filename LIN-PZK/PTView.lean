import PZK

/-! Projection to a symbol of the fixed alphabet used by the converter. -/

noncomputable section
namespace Fast
open LinearTest PZK PZK.Input PZK.Input.Index

def view {H : Type} (w : Instance) (k : ℕ)
    (a : IndexedTape.Letter Key (PZK.Input.Index.Group w) H) : Block.Symbols H :=
  match Dummy.read w a with
  | .inl b => .inl b
  | .inr g => .inr (Time.plane g.val k)

theorem view_incl {H : Type} (w : Instance) (k : ℕ)
    (b : BitGame.Name (Draw.Ground 8) Dummy.J H) :
    view w k (Dummy.incl w b) = .inl b := by
  rcases b with _ | (g | a) <;> rfl

theorem view_ext {H : Type} (w : Instance) (k : ℕ) (g : PZK.Input.Index.Group w) :
    view w k (IndexedTape.ext Key H g) = .inr (Time.plane g.val k) := rfl

theorem view_alphabet {H : Type} {p L s : ℕ} [Fact p.Prime]
    (D : Block H p L s) (w : Instance) (k : Fin (Time.Encode.span p (D.compressed w))) :
    view (H := H) w k.val = Time.Encode.symbol (D.alphabet w) k := by
  funext a
  rcases a with _ | ((_ | _) | _) <;> rfl

end Fast
