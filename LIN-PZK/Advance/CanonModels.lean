import Advance.CanonBase

/-! Exact row and variable identification, allowing two extra
incidence bits on the physical tape. -/
namespace LinearTest.Canon

structure Models (S : Sampler) (G : Game.LCS) where
  e : (Fin S.tape → Bool) ≃ ((Fin G.tape → Bool) × (Fin 2 → Bool))
  row : ∀ t u, S.name (Flat.bitsEquiv _ t).val = S.name (Flat.bitsEquiv _ u).val ↔
    G.draw (e t).1 = G.draw (e u).1
  arity : ∀ t, (if S.single (Flat.bitsEquiv _ t).val then 1 else 4) = G.arity (G.draw (e t).1)
  rhs : ∀ t, S.rhs (Flat.bitsEquiv _ t).val = G.rhs (G.draw (e t).1)
  port : ∀ t u (i : Fin (G.arity (G.draw (e t).1))) (j : Fin (G.arity (G.draw (e u).1))),
    S.label (Flat.bitsEquiv _ t).val i.val = S.label (Flat.bitsEquiv _ u).val j.val ↔
      G.port (G.draw (e t).1) i = G.port (G.draw (e u).1) j

end LinearTest.Canon
