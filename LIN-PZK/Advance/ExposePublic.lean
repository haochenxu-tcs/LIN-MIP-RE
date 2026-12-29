import Advance.ExposeAliases

/-! # Semantic requirements on an entire public row, before encoding -/
noncomputable section
namespace LinearTest.Time.Clock
open Parity

structure PublicRows {T V : Type} {n m b : ℕ} (s : Bits n → Snapshot T V m b)
    (G : Game.LCS) (e : Bits n ≃ Bits G.tape × Digits 2) : Prop where
  coherent : ∀ t u, (s t).1 = (s u).1 → s t = s u
  distinct : ∀ t, (s t).2.1 = false → Function.Injective (s t).2.2.2
  row : ∀ t u, (s t).1 = (s u).1 ↔ G.draw (e t).1 = G.draw (e u).1
  shape : ∀ t, (if (s t).2.1 then 1 else 4) = G.arity (G.draw (e t).1) ∧
    (s t).2.2.1 = G.rhs (G.draw (e t).1)
  port : ∀ t u (i : Fin (G.arity (G.draw (e t).1))) (j : Fin (G.arity (G.draw (e u).1))),
    (s t).2.2.2 (four i.val) = (s u).2.2.2 (four j.val) ↔
      G.port (G.draw (e t).1) i = G.port (G.draw (e u).1) j

theorem PublicRows.congr {T V : Type} {n m b : ℕ} {s w : Bits n → Snapshot T V m b}
    {G : Game.LCS} {e : Bits n ≃ Bits G.tape × Digits 2}
    (hs : PublicRows s G e) (he : ∀ z, w z = s z) : PublicRows w G e := by
  rw [funext he]
  exact hs

end LinearTest.Time.Clock
