import TapeRecord
import LinearTest.Game
import LinearTest.Sampling

/-! # A coupling between abstract typed row names and a parity game -/
namespace PZK.TapeRecord
open LinearTest Game Parity

structure Models {R V : Type} {t : ℕ} (s : Bits t → TapeRecord R V) (G : LCS) where
  e : Bits t ≃ Bits G.tape
  row : ∀ x y, (s x).name = (s y).name ↔ G.draw (e x) = G.draw (e y)
  arity : ∀ x, (s x).arity = G.arity (G.draw (e x))
  rhs : ∀ x, (s x).rhs = G.rhs (G.draw (e x))
  port : ∀ x y (i : Fin (G.arity (G.draw (e x)))) (j : Fin (G.arity (G.draw (e y)))),
    (s x).label ⟨i.val % 4,Nat.mod_lt _ (by decide)⟩ =
      (s y).label ⟨j.val % 4,Nat.mod_lt _ (by decide)⟩ ↔
    G.port (G.draw (e x)) i = G.port (G.draw (e y)) j

end PZK.TapeRecord
