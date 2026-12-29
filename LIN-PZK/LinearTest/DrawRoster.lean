import LinearTest.DrawWin

/-! # A finite dyadic structural sampler
The index set is fixed across instances. It contains one centrality
check per tuple generator, one conjugation check per generator, mover
and sign, and any prescribed extra finite list. Padding repeats a fixed
centrality check. All native labels share one and the same embedding. -/
noncomputable section
namespace LinearTest.Draw
open Finset Parity Test Words Atom
open scoped BigOperators Classical

section
variable {I J : Type} {m t : ℕ}

def pick [Fintype I] (defaultIndex : I) (z : Bits t) : I :=
  let i := (Flat.bitsEquiv t z).val
  if h : i < Fintype.card I then (Fintype.equivFin I).symm ⟨i,h⟩ else defaultIndex

theorem pick_onto [Fintype I] (defaultIndex : I) (h : Fintype.card I ≤ 2^t) :
    Function.Surjective (fun z : Bits t => pick defaultIndex z) := by
  intro i
  let a := Fintype.equivFin I i
  refine ⟨(Flat.bitsEquiv t).symm (Fin.castLE h a),?_⟩
  simp [pick,a]

def promote (m : ℕ) : Test I → Test (Label I m)
  | .raw w => .raw (rename Sum.inl w)
  | .mask l => .mask (l.map fun y => (rename Sum.inl y.1,y.2))
  | .second a b => .second (rename Sum.inl a) (rename Sum.inl b)

theorem promote_bounded {n L : ℕ} (a : Test I) (h : Bounded n L a) :
    Bounded n L (promote m a) := by
  cases a with
  | mask l =>
    obtain ⟨hl,hw⟩ := h
    refine ⟨by simp [hl],?_⟩
    intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    simpa [rename] using hw b hb
  | _ => simpa [promote,Bounded,rename] using h

theorem promote_reads (u : W (Label I m) → Bool) (a : Test I) :
    reads u (promote m a) =
    (reads (u ∘ rename Sum.inl) a).map (rename Sum.inl) := by
  cases a with
  | raw w => simp [promote,reads]; split <;> simp
  | _ => simp [promote,reads,Function.comp_def]

theorem promote_rel (a b : W I) :
    promote m (.raw (rel a b)) =
      .raw (rel (rename Sum.inl a) (rename Sum.inl b)) := by
  simp [promote,rel,rename,Test.inv,List.map_reverse,Function.comp_def]

theorem rename_comp (g : J → I) (w : W J) :
    rename (Sum.inl : I → Label I m) (rename g w) =
    rename (fun a => Sum.inl (g a)) w := by simp [rename,Function.comp_def]

theorem promote_internal (a : Test I) (w : W (Label I m))
    (hw : w ∈ reads (fun _ => true) (promote m a)) (b : Label I m × Bool) (hb : b ∈ w) :
    parse b.1 = none := by
  rw [promote_reads] at hw
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hw
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp hb
  rfl

end

namespace Plan
variable {r k : ℕ} {O : Type} (P : ℕ → Plan r k O)

/-- The input data of the sampler. The structural rewrites are literal words
in a fixed tuple alphabet, independent of the instance. -/
structure Roster where
  D : Type
  K : Type
  U : Type
  [fd : Fintype D]
  [fk : Fintype K]
  [fu : Fintype U]
  inner : D → ∀ i, (P i).Native
  g : K → ∀ i, (P i).Native
  mark : K
  name : ∀ i, Gamma → (P i).Native
  rewrite : D ⊕ AnchorSet → K → Bool → W K
  extra : U → ∀ i, Test (P i).Native
  select : ∀ i, W (P i).Alphabet → Bool

namespace Roster
attribute [instance] fd fk fu
variable {P} (R : Roster P)

abbrev Mover := R.D ⊕ AnchorSet
abbrev Case := R.K ⊕ (R.Mover × R.K × Bool) ⊕ R.U

def move : R.Mover → ∀ i, (P i).Native :=
  Sum.elim R.inner (fun a i => R.name i a.val)

def source (i : ℕ) : R.Case → Test (P i).Native
  | .inl j => .raw (rel [(R.g R.mark i,true),(R.g j i,true)]
      [(R.g j i,true),(R.g R.mark i,true)])
  | .inr (.inl (a,j,s)) =>
      .raw (rel [(R.move a i,!s),(R.g j i,true),(R.move a i,s)]
        (rename (fun b => R.g b i) (R.rewrite a j s)))
  | .inr (.inr j) => R.extra j i

def emit (i : ℕ) (c : R.Case) : Test (P i).Alphabet := promote (P i).m (R.source i c)

def sample (i : ℕ) (z : Bits (P i).t) : Test (P i).Alphabet :=
  R.emit i (pick (.inl R.mark : R.Case) z)

theorem internal (i) : (P i).Internal (R.sample i) :=
  fun _ _ hw _ hb => promote_internal _ _ hw _ hb

theorem covered {t : ℕ} (hbits : ∀ i, Fintype.card R.Case ≤ 2^(P i).t)
    (ht : ∀ i, (P i).t ≤ t) (c : R.Case) (i : ℕ)
    (f : W (P i).Alphabet → ℝ) (hn : ∀ w, 0 ≤ f w) :
    rawValue f (R.emit i c) ≤ 2^t * rawMean (R.sample i) f := by
  obtain ⟨z,hz⟩ := pick_onto (.inl R.mark : R.Case) (hbits i) c
  have nn (z : Bits (P i).t) : 0 ≤ rawValue f (R.sample i z) := by
    cases R.sample i z with
    | raw => exact hn _
    | _ => exact le_rfl
  have he : R.sample i z = R.emit i c := congrArg (R.emit i) hz
  rw [← he]
  exact (tape_term _ nn z).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (ht i)) (mean_nn f hn _))

theorem central {t : ℕ} (hbits : ∀ i, Fintype.card R.Case ≤ 2^(P i).t)
    (ht : ∀ i, (P i).t ≤ t) (j : R.K) :
    Commutes R.sample (fun i => .inl (R.g R.mark i)) (fun i => .inl (R.g j i)) := by
  refine ⟨2^t,?_⟩
  intro i f hn
  have h := R.covered hbits ht (.inl j) i f hn
  rw [emit,source,promote_rel] at h
  exact h

theorem conjugation {t : ℕ} (hbits : ∀ i, Fintype.card R.Case ≤ 2^(P i).t)
    (ht : ∀ i, (P i).t ≤ t) (a : R.Mover) :
    Moves R.sample (fun j i => .inl (R.g j i)) (fun i => .inl (R.move a i)) := by
  intro j s
  refine ⟨R.rewrite a j s,2^t,?_⟩
  intro i f hn
  have h := R.covered hbits ht (.inr (.inl (a,j,s))) i f hn
  rw [emit,source,promote_rel,rename_comp] at h
  exact h

end Roster
end Plan
end LinearTest.Draw
