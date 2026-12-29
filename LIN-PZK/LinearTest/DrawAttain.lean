import LinearTest.DrawHonest
import LinearTest.DrawStrategy

/-! # Finite honest strategies on the very same sampler
The arithmetic assumption concerns the abstract bits at each internal root
and each external base. The assignment is fixed on every chart letter,
bit, mark and external group label. Auxiliary labels are available to the
structural words and anchor generators. -/
noncomputable section
namespace LinearTest.Draw.Plan
open Finset Parity Test BitGame ChartsRecovery Atom Equiv Words SemidirectProduct
open scoped BigOperators Classical Matrix

variable {r k : ℕ} {O : Type} (P : Plan r k O) (V : O → Shape r) (M : ℕ)

def Exact (f : P.HonestTable V M) : Prop :=
  ∀ a s x, P.accept a (P.tuple V M f a s x) = true

section
variable (p : ℕ) [Fact p.Prime]

abbrev Element := Tag.Integral (Action p (action r P.m M) P.J) Three
abbrev Auxiliary := Three × P.H → P.Element M p

variable (f : P.HonestTable V M)

def embed : Motion r P.m →* P.Element M p :=
  inr.comp ((BitGame.act p (action r P.m M) (P.paint V M f)).comp inr)

def externalRep : GroupAt P.m →* P.Element M p :=
  (P.embed V M p f).comp (MonoidHom.inr _ _)

def canonical : Name (Label (Ground r) P.m) P.J P.H → P.Element M p :=
  BitGame.assign (names p (action r P.m M) (P.paint V M f) (motion r P.m)
    (fun _ _ => 0))

def assignment (aux : P.Auxiliary M p) (j : P.Alphabet) : P.Element M p :=
  match regroup.symm j with
  | some (.inr (.inr h)) => aux h
  | x => P.canonical V M p f x

variable (aux : P.Auxiliary M p)

theorem assign_external (h : GroupAt P.m) :
    P.assignment V M p f aux (.inr h) = P.externalRep V M p f h := rfl

theorem assign_mark :
    P.assignment V M p f aux (.inl none) =
      Tag.mark (Action p (action r P.m M) P.J) Three := rfl

theorem assign_motion (a : Ground r) :
    P.assignment V M p f aux (.inl (some (.inl a))) = P.embed V M p f (ground r a,1) := rfl

theorem assign_aux (a : Three × P.H) :
    P.assignment V M p f aux (.inl (some (.inr (.inr a)))) = aux a := rfl

def passes := DualHonest (lin p (action r P.m M) P.J) (marked p (action r P.m M) P.J)
  (P.assignment V M p f aux)

theorem honest_query (h : P.Exact V M f) (a : Parameters P.m P.t) (s : Bits k) :
    P.passes V M p f aux (run P.H (P.probe a).native s) := by
  apply run_dual _ _ _ (P.canonical V M p f)
  · intro i
    unfold assignment
    rw [Equiv.symm_apply_apply]
  · intro j
    unfold assignment
    rw [Equiv.symm_apply_apply]
  · apply BitGame.honest
    intro x
    rw [P.tuple_read V M f a x]
    exact h a _ _

theorem honest_remaining (h : P.Exact V M f) (v : P.Base)
    (hv : ∀ z, P.passes V M p f aux (v z)) :
    ∀ z, P.passes V M p f aux (P.remaining v z) := by
  unfold remaining sampler
  refine join_all ?_
  intro x
  refine join_all ?_
  intro y
  refine mix_all hv (join_all ?_)
  exact fun z s => P.honest_query V M p f aux h (x,y,z) s

variable (name : Gamma → P.Native)

def Anchored : Prop :=
  ∀ a ∈ Set.range choose,
    P.assignment V M p f aux (.inl (name a)) = P.externalRep V M p f (reduction P.m a)

theorem honest_anchors (ha : P.Anchored V M p f aux name) :
    ∀ z, P.passes V M p f aux (externalTests name P.m z) := by
  intro z
  have he := block_exact Sum.inr (fun a => Sum.inl (name a)) choose (generator P.m)
    (P.externalRep V M p f) (P.assignment V M p f aux)
    (P.assign_external V M p f aux) ha p (.inl none) z
  obtain ⟨w,hw⟩ := block_raw (I := P.Alphabet) Sum.inr
    (fun a => Sum.inl (name a)) choose (generator P.m) z
  unfold externalTests
  rw [hw] at he ⊢
  exact raw_identity _ _ _ _ he

theorem honest_full (h : P.Exact V M f) (v : P.Base)
    (hv : ∀ z, P.passes V M p f aux (v z)) (ha : P.Anchored V M p f aux name) :
    ∀ z, P.passes V M p f aux (P.full name v z) :=
  mix_all (P.honest_anchors V M p f aux name ha) (P.honest_remaining V M p f aux h v hv)

theorem attained [NeZero M] (h2 : (2 : ZMod p) ≠ 0) (h : P.Exact V M f)
    {F : Finset (Fin r → ℤ)} (hF : P.Fixed F) {L : ℕ} (hL : Draw.width F ≤ L)
    (v : P.Base) (hb : ∀ z, Test.Bounded k (2*L+3) (v z))
    (hv : ∀ z, P.passes V M p f aux (v z)) (ha : P.Anchored V M p f aux name) :
    Game.attained (Test.game p k (2*L+3) (P.full name v) (.inl none)) := by
  letI : Finite (BitGame.Base (action r P.m M) P.J) := Tag.Bits.finite_sample _
  exact dual_attained _ _ (P.assignment V M p f aux) k (2*L+3) (P.full name v) (.inl none)
    (P.full_bounded name v hF hL hb) h2 (marked_ne p (action r P.m M) P.J)
    (P.assign_mark V M p f aux) (P.honest_full V M p f aux name h v hv ha)

end
end LinearTest.Draw.Plan
