import LinearTest.DrawGround
import LinearTest.DrawTransfer

/-! # One arithmetic tape before and after point extraction
A plan is the finite query data of an instance. Neither the verifier nor
the target predicate law refers to the unknown period, selected ranks or
decoded bits. The address tape, port order, and predicate are shared. -/
noncomputable section
namespace LinearTest.Draw
open Finset Parity Test BitGame ExternalPorts ChartsRecovery Atom
open scoped BigOperators Classical

structure Plan (r k : ℕ) (O : Type) where
  m : ℕ
  t : ℕ
  pos : 0 < m
  E : Residue m
  J : Type
  H : Type
  [fj : Fintype J]
  [fh : Fintype H]
  ty : J × Residue m → O
  step : Parameters m t → Fin k → Fin r → ℤ
  key : Parameters m t → Fin k → J
  site : Parameters m t → Fin k → Option (Fin 5)
  accept : Parameters m t → Bits k → Bool

namespace Plan
attribute [instance] fj fh

variable {r k : ℕ} {O : Type} (P : Plan r k O)

abbrev Native := Name (Ground r) P.J P.H
abbrev Alphabet := Label P.Native P.m
abbrev Base := Bits P.t → Test P.Alphabet

def ports (a : Parameters P.m P.t) (i : Fin k) :=
  (translate (P.step a i),P.key a i,P.site a i)

def addressAt (a : Parameters P.m P.t) (i : Fin k) : Residue P.m :=
  siteAt P.E (tape a.1 a.2.1 a.2.2 k) (P.site a i)

/-- The target tape is defined directly from the input syntax. -/
def target : Tape r O Bool where
  J := P.J × Residue P.m
  Ω := Parameters P.m P.t
  ty := P.ty
  ar _ := k
  name a i := (P.key a i,P.addressAt a i)
  off := P.step
  accept a z := P.accept a z = true

def probe := query P.E P.ports P.accept

theorem probe_chart (a : Parameters P.m P.t) :
    chart (P.probe a) =
    ⟨k,fun i => (translate (P.step a i),P.key a i,P.addressAt a i),P.accept a⟩ := rfl

theorem addressAt_eq (a : Parameters P.m P.t) (i : Fin k) :
    P.addressAt a i =
      (P.site a i).elim 0 (Draw.site P.E (address P.m a.1) (address P.m a.2.1)) := by
  cases he : P.site a i <;> simp [addressAt,siteAt,he,locate,tape]

def remaining (v : P.Base) := sampler P.E P.ports P.accept v
def full (name : Gamma → P.Native) (v : P.Base) := anchored name (P.remaining v)

def Fixed (F : Finset (Fin r → ℤ)) : Prop := ∀ a i, P.step a i ∈ F

def Internal (v : P.Base) : Prop :=
  ∀ z, ∀ w ∈ reads (fun _ => true) (v z), ∀ a ∈ w, parse a.1 = none

theorem sites (v : P.Base) (h : P.Internal v) : UsesSites P.E (P.remaining v) :=
  sampler_sites _ _ _ _ h

theorem bounded (v : P.Base) {F : Finset (Fin r → ℤ)} (hF : P.Fixed F) {L : ℕ} (hL : Draw.width F ≤ L)
    (hv : ∀ z, Test.Bounded k (2*L+3) (v z)) :
    ∀ z, Test.Bounded k (2*L+3) (P.remaining v z) :=
  sampler_bounded _ _ _ _ (fun a i => (width_le F _ (hF a i)).trans hL) hv

theorem full_bounded (name : Gamma → P.Native) (v : P.Base) {F : Finset (Fin r → ℤ)}
    (hF : P.Fixed F) {L : ℕ} (hL : Draw.width F ≤ L) (hv : ∀ z, Test.Bounded k (2*L+3) (v z)) :
    ∀ z, Test.Bounded k (2*L+3) (P.full name v z) :=
  adjoin_bounded _ _ _ (by omega) (P.bounded v hF hL hv)

theorem length_full : (length P.m + (P.m+(P.m+suffix P.t k)) + 1) =
    39*P.m + 2*P.t + k + 13 := by rw [length_eq];unfold suffix;omega

end Plan
end LinearTest.Draw
