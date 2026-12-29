import Advance.CanonUpper

/-! Effective descriptions up to relabelling on the sampled support.
The original question numbering, tape refinements and bijections need
no computability hypotheses. Arity is unrestricted here. -/
namespace LinearTest.Game.SameDraw
variable {G H T : LCS} {J K R S : Type}

def extendTape (d : SameDraw G H J K) (M : Type) : SameDraw G H (J × M) (K × M) where
  e := (Equiv.prodAssoc _ _ _).symm.trans
    ((Equiv.prodCongr d.e (Equiv.refl M)).trans (Equiv.prodAssoc _ _ _))
  «alias» t u := d.alias (t.1,t.2.1) (u.1,u.2.1)
  arity t := d.arity (t.1,t.2.1)
  rhs t := d.rhs (t.1,t.2.1)
  port t u i j := d.port (t.1,t.2.1) (u.1,u.2.1) i j

def changeTape (G : LCS) (e : J ≃ K) : SameDraw G G J K where
  e := Equiv.prodCongr (Equiv.refl _) e
  «alias» _ _ := Iff.rfl
  arity _ := rfl
  rhs _ := rfl
  port _ _ _ _ := Iff.rfl

def joinTape (d : SameDraw G H J K) (f : SameDraw H T R S) :
    SameDraw G T (J × R) (K × S) :=
  ((d.extendTape R).trans (changeTape H (Equiv.prodComm K R))).trans
    ((f.extendTape K).trans (changeTape T (Equiv.prodComm S K)))

end LinearTest.Game.SameDraw

namespace LinearTest.Canon

variable {X : Type} [Primcodable X] {G : X → Game.LCS}

def Renumbered (G : X → Game.LCS) : Prop :=
  ∃ H : X → Game.LCS, Flat.ClockAccess H ∧ ∀ x,
    ∃ (J K : Type) (_ : Fintype J) (_ : Fintype K) (_ : Nonempty J) (_ : Nonempty K),
      Nonempty (Game.SameDraw (G x) (H x) J K)

theorem Effective.renumbered {F : X → Sampler} (h : Effective F)
    (hm : ∀ x, Nonempty (Models (F x) (G x))) : Renumbered G := by
  refine ⟨fun x => (F x).game,h.access,fun x => ?_⟩
  obtain ⟨m⟩ := hm x
  exact ⟨(Fin 2 → Bool),PUnit,inferInstance,inferInstance,inferInstance,inferInstance,
    ⟨m.sameDraw.symm⟩⟩

namespace Renumbered
variable {L : X → Prop}

theorem congr {H : X → Game.LCS} (h : Renumbered G)
    (e : ∀ x, ∃ (J K : Type) (_ : Fintype J) (_ : Fintype K)
       (_ : Nonempty J) (_ : Nonempty K), Nonempty (Game.SameDraw (H x) (G x) J K)) :
    Renumbered H := by
  obtain ⟨T,hT,f⟩ := h
  refine ⟨T,hT,fun x => ?_⟩
  obtain ⟨J,K,_ij,_ik,_nj,_nk,⟨d⟩⟩ := e x
  obtain ⟨R,S,_ir,_is,_nr,_ns,⟨w⟩⟩ := f x
  exact ⟨J × R,K × S,inferInstance,inferInstance,inferInstance,inferInstance,⟨d.joinTape w⟩⟩

theorem strict_re (h : Renumbered G) (q : ℚ) :
    REPred fun x => (q : ℝ) < Game.value (G x) := by
  obtain ⟨H,hH,e⟩ := h
  refine (hH.strict_re q).of_eq fun x => ?_
  obtain ⟨J,K,_ij,_ik,_nj,_nk,⟨d⟩⟩ := e x
  rw [d.value]

theorem gap_upper (h : Renumbered G) {s c : ℝ} (hs : s < c)
    (hy : ∀ x, L x → c ≤ Game.value (G x))
    (hn : ∀ x, ¬ L x → Game.value (G x) ≤ s) : REPred L := by
  obtain ⟨q,hl,hu⟩ := exists_rat_btwn hs
  refine (h.strict_re q).of_eq fun x => ⟨fun hx => ?_,fun hx => hu.trans_le (hy x hx)⟩
  by_contra h
  exact (not_lt.mpr (hn x h)) (hl.trans hx)

theorem upper (h : Renumbered G) {s : ℝ} (hs : s < 1)
    (hy : ∀ x, L x → Game.attained (G x))
    (hn : ∀ x, ¬ L x → Game.value (G x) ≤ s) : REPred L :=
  h.gap_upper hs (fun x hx => (Game.attained_value (hy x hx)).ge) hn

end Renumbered
end LinearTest.Canon

namespace LinearTest.Flat
theorem ClockAccess.renumbered {X : Type} [Primcodable X] {G : X → Game.LCS}
    (h : ClockAccess G) : Canon.Renumbered G :=
  ⟨G,h,fun x => ⟨PUnit,PUnit,inferInstance,inferInstance,inferInstance,inferInstance,
    ⟨Game.SameDraw.refl (G x) PUnit⟩⟩⟩
end LinearTest.Flat
