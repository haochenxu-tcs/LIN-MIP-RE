import LinearTest.Game

/-! # Equivalence on the support of a binary constraint sampler
The extra factors refine the uniform probability spaces. They are hidden
from both players. The two directions of the equivalences preserve every
coincidence of sampled rows and variable questions, including coincidences
between different sampled rows. Unused questions are unconstrained. -/
noncomputable section
namespace LinearTest.Game
open Filter Finset
open scoped Classical BigOperators

structure SameDraw (G H : LCS) (J K : Type) where
  e : ((Fin G.tape → Bool) × J) ≃ ((Fin H.tape → Bool) × K)
  «alias» : ∀ t u, G.draw t.1 = G.draw u.1 ↔ H.draw (e t).1 = H.draw (e u).1
  arity : ∀ t, G.arity (G.draw t.1) = H.arity (H.draw (e t).1)
  rhs : ∀ t, G.rhs (G.draw t.1) = H.rhs (H.draw (e t).1)
  port : ∀ t u (i : Fin (G.arity (G.draw t.1))) (j : Fin (G.arity (G.draw u.1))),
    G.port (G.draw t.1) i = G.port (G.draw u.1) j ↔
    H.port (H.draw (e t).1) (Fin.cast (arity t) i) =
      H.port (H.draw (e u).1) (Fin.cast (arity u) j)

namespace SameDraw
variable {G H L : LCS} {J K M : Type} (d : SameDraw G H J K)

def refl (G : LCS) (J : Type) : SameDraw G G J J where
  e := Equiv.refl _
  «alias» _ _ := Iff.rfl
  arity _ := rfl
  rhs _ := rfl
  port _ _ _ _ := Iff.rfl

theorem port_at (t u : (Fin G.tape → Bool) × J)
    (i : Fin (G.arity (G.draw t.1))) (j : Fin (G.arity (G.draw u.1)))
    (a : Fin (H.arity (H.draw (d.e t).1))) (b : Fin (H.arity (H.draw (d.e u).1)))
    (ha : i.val = a.val) (hb : j.val = b.val) :
    G.port (G.draw t.1) i = G.port (G.draw u.1) j ↔
      H.port (H.draw (d.e t).1) a = H.port (H.draw (d.e u).1) b := by
  have h₁ : Fin.cast (d.arity t) i = a := Fin.ext ha
  have h₂ : Fin.cast (d.arity u) j = b := Fin.ext hb
  rw [d.port,h₁,h₂]

def symm : SameDraw H G K J where
  e := d.e.symm
  «alias» t u := by simpa using (d.alias (d.e.symm t) (d.e.symm u)).symm
  arity t := by simpa using (d.arity (d.e.symm t)).symm
  rhs t := by simpa using (d.rhs (d.e.symm t)).symm
  port t u i j := by
    have h := d.port_at (d.e.symm t) (d.e.symm u)
    rw [d.e.apply_symm_apply,d.e.apply_symm_apply] at h
    exact (h _ _ i j rfl rfl).symm

def trans (d' : SameDraw H L K M) : SameDraw G L J M where
  e := d.e.trans d'.e
  «alias» t u := (d.alias t u).trans (d'.alias _ _)
  arity t := (d.arity t).trans (d'.arity _)
  rhs t := (d.rhs t).trans (d'.rhs _)
  port t u i j := (d.port t u i j).trans (d'.port _ _ _ _)

end SameDraw
end LinearTest.Game
