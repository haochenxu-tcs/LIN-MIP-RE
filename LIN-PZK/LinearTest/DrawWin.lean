import LinearTest.DrawAttain
import LinearTest.DrawPadded

/-! # Padded arithmetic completeness and native names for the anchors -/
noncomputable section
namespace LinearTest.Draw
open Finset Parity Test BitGame ChartsRecovery Atom
open scoped BigOperators Classical Matrix

variable {r k : ℕ} {O : Type} (t : ℕ) (H : Type) [Fintype H] (P : Plan r k O)
  (V : O → Shape r) (M : ℕ)

theorem padded_tuple (f : P.HonestTable V M)
    (a : Parameters P.m (P.t+t)) (s : Residue P.m) (x : Fin r → ZMod M) :
    (padded t H P).tuple V M f a s x =
      P.tuple V M f (discard t P a) s x := by
  funext i
  dsimp only [Plan.tuple]
  rw [padded_address]
  rfl

theorem padded_exact (f : P.HonestTable V M) (h : P.Exact V M f) :
    (padded t H P).Exact V M f := by
  intro a s x
  rw [padded_tuple]
  exact h _ _ _

abbrev AnchorSet := ↥(Set.range choose)
abbrev Reserve (H : Type) := H ⊕ AnchorSet

def reserveName (a : Gamma) : (padded t (Reserve H) P).Native :=
  if h : a ∈ Set.range choose then some (.inr (.inr (0,Sum.inr ⟨a,h⟩))) else none

theorem reserveName_injective : Set.InjOn (reserveName t H P) (Set.range choose) := by
  intro a ha b hb e
  simp only [reserveName,dif_pos ha,dif_pos hb,Option.some.injEq,Sum.inr.injEq,
    Prod.mk.injEq,true_and] at e
  exact congrArg Subtype.val (Sum.inr.inj e)

variable (p : ℕ) [Fact p.Prime]

def reserveAux (f : P.HonestTable V M)
    (aux : Three × H → P.Element M p) : (padded t (Reserve H) P).Auxiliary M p :=
  fun j => Sum.elim (fun h => aux (j.1,h))
    (fun a : AnchorSet => P.externalRep V M p f (reduction P.m a.val)) j.2

theorem reserve_anchored (f : P.HonestTable V M) (aux : Three × H → P.Element M p) :
    (padded t (Reserve H) P).Anchored V M p f (reserveAux t H P V M p f aux)
      (reserveName t H P) := by
  intro a ha
  rw [reserveName,dif_pos ha]
  rfl

namespace Plan.Presentation
variable {L : ℕ} {Q : ℕ → Plan r k O} (D : Presentation Q L)

theorem verifier_attained [NeZero M] (i : ℕ) (h2 : (2 : ZMod p) ≠ 0)
    {F : Finset (Fin r → ℤ)} (hF : (Q i).Fixed F) (hL : Draw.width F ≤ L)
    (hmark : D.y i = .inl none) (f : (Q i).HonestTable V M) (h : (Q i).Exact V M f)
    (aux : (Q i).Auxiliary M p)
    (hv : ∀ z, (Q i).passes V M p f aux (D.v i z))
    (ha : (Q i).Anchored V M p f aux (D.name i)) :
    Game.attained (D.verifier p i) := by
  rw [verifier,hmark]
  exact (Q i).attained V M p f aux (D.name i) h2 h hF hL _ (D.bounded i) hv ha

end Plan.Presentation
end LinearTest.Draw
