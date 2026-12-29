import Advance.CanonModels
import Advance.CanonGame
import Advance.AliasDraw

/-! All and only the observed question coincidences are preserved by
canonicalization, including across distinct row occurrences. -/
noncomputable section
namespace LinearTest.Canon

def Models.sameDraw {S : Sampler} {G : Game.LCS} (h : Models S G) :
    Game.SameDraw S.game G PUnit (Fin 2 → Bool) where
  e := (Equiv.prodPUnit _).trans h.e
  «alias» t u := (S.draw_eq _ _).trans (h.row t.1 u.1)
  arity t := (S.draw_arity _).trans (h.arity t.1)
  rhs t := (S.draw_rhs _).trans (h.rhs t.1)
  port t u i j := (S.port_eq _ _ i j).trans
    (h.port t.1 u.1 (Fin.cast ((S.draw_arity _).trans (h.arity t.1)) i)
      (Fin.cast ((S.draw_arity _).trans (h.arity u.1)) j))

end LinearTest.Canon
