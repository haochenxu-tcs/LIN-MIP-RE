import LinearTest.DrawRoster

/-! # Building a presentation from its finite roster
The remaining checks are syntax and size bounds on the source list.
No probability, matrix, or limiting statement is part of the input. -/
noncomputable section
namespace LinearTest.Draw.Plan.Roster
open Finset Parity Test Words Atom ChartsRecovery
open scoped BigOperators Classical

variable {r k : ℕ} {O : Type} {P : ℕ → Plan r k O} (R : Roster P)
  {L t : ℕ}

structure Checked (L t : ℕ) : Prop where
  length_pos : 1 ≤ L
  enough : ∀ i, Fintype.card R.Case ≤ 2^(P i).t
  maximum : ∀ i, (P i).t ≤ t
  short : ∀ a j s, (R.rewrite a j s).length ≤ 2*L
  extra : ∀ a i, Bounded k (2*L+3) (R.extra a i)
  live : ∀ i j, (P i).ArithmeticName j → ∃ a, R.inner a i = j
  reads : ∀ i c, ∀ w ∈ Test.reads (R.select i ∘ rename Sum.inl) (R.source i c),
    ∀ a ∈ w, ∃ d, R.inner d i = a.1

theorem bounded (h : R.Checked L t) (i : ℕ) (z : Bits (P i).t) :
    Bounded k (2*L+3) (R.sample i z) := by
  apply promote_bounded
  let c : R.Case := pick (.inl R.mark) z
  change Bounded k (2*L+3) (R.source i c)
  rcases c with j|⟨a,j,s⟩|b
  · have := h.length_pos
    simp [source,Bounded,rel,Test.inv]
    omega
  · have := h.short a j s
    simp [source,Bounded,rel,Test.inv,rename]
    omega
  · exact h.extra b i

theorem names (h : R.Checked L t) (i : ℕ) (j : (P i).Native)
    (hj : used (R.select i) (R.sample i) (.inl j) ∨ (P i).ArithmeticName j) :
    ∃ a, R.inner a i = j := by
  rcases hj with ⟨z,w,hw,b,hb⟩|ha
  · unfold sample emit at hw
    rw [promote_reads] at hw
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
    obtain ⟨a,ha,he⟩ := List.mem_map.mp hb
    obtain ⟨d,hd⟩ := h.reads i _ v hv a ha
    exact ⟨d,hd.trans (Sum.inl.inj (congrArg Prod.fst he))⟩
  · exact h.live _ _ ha

def presentation (h : R.Checked L t) : Presentation P L where
  D := R.D
  K := R.K
  name := R.name
  inner := R.inner
  g := R.g
  mark := R.mark
  u := R.select
  v := R.sample
  internal := R.internal
  bounded := R.bounded h
  names := R.names h
  central := R.central h.enough h.maximum
  moves a := R.conjugation h.enough h.maximum (.inl a)
  anchor a ha := R.conjugation h.enough h.maximum (.inr ⟨a,ha⟩)

section
variable (i : ℕ) (V : O → Shape r) (M p : ℕ) [Fact p.Prime]
  (f : (P i).HonestTable V M) (aux : (P i).Auxiliary M p)

def values (j : R.K) := (P i).assignment V M p f aux (.inl (R.g j i))
def image (a : R.Mover) := (P i).assignment V M p f aux (.inl (R.move a i))

/-- The exact finite-dimensional word equalities for the raw part of
the roster and the explicit dual tests for its extra entries. -/
structure Honest : Prop where
  central : ∀ j, Commute (R.values i V M p f aux R.mark) (R.values i V M p f aux j)
  conjugate : ∀ a j s, let u := R.image i V M p f aux a
    (if s then u⁻¹ else u) * R.values i V M p f aux j * (if s then u else u⁻¹) =
      word (orient (R.values i V M p f aux)) (R.rewrite a j s)
  extra : ∀ x, (P i).passes V M p f aux (promote (P i).m (R.extra x i))

theorem honest (h : R.Honest i V M p f aux) (z : Bits (P i).t) :
    (P i).passes V M p f aux (R.sample i z) := by
  let c : R.Case := pick (.inl R.mark) z
  change (P i).passes V M p f aux (R.emit i c)
  rcases c with j|⟨a,j,s⟩|b
  · rw [emit,source,promote_rel]
    apply raw_identity
    rw [rel,MarkerWord.append,inv_eval,mul_inv_eq_one]
    simp only [rename,List.map_cons,List.map_nil,word,orient,if_true,mul_one]
    exact (h.central j).eq
  · rw [emit,source,promote_rel,rename_comp]
    apply raw_identity
    rw [rel,MarkerWord.append,inv_eval,mul_inv_eq_one,rename_eval,rename_eval]
    simp only [word,orient,if_true,mul_one,← mul_assoc]
    cases s
    · exact h.conjugate a j false
    · exact h.conjugate a j true
  · exact h.extra b

theorem attained [NeZero M] (h : R.Checked L t) (h2 : (2 : ZMod p) ≠ 0)
    {F : Finset (Fin r → ℤ)} (hF : (P i).Fixed F) (hL : Draw.width F ≤ L)
    (hmark : R.g R.mark i = none) (hexact : (P i).Exact V M f)
    (hwords : R.Honest i V M p f aux)
    (ha : (P i).Anchored V M p f aux (R.name i)) :
    Game.attained ((R.presentation h).verifier p i) :=
  Presentation.verifier_attained V M p (R.presentation h) i h2 hF hL
    (congrArg Sum.inl hmark) f hexact aux (R.honest i V M p f aux hwords) ha

end
end LinearTest.Draw.Plan.Roster
