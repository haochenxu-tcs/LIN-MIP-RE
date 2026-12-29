import Recovery.HonSystem
import Recovery.TimeWorld

/-! # One fixed structural test list for an honest system

The list contains the actual centrality words, actual conjugation words
and all extra tests. Its alphabet, number of selector bits, marker, anchor
names and width bound are independent of the instance. No execution of
the arithmetic plan or its internal table is used to select these tests.
-/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000
namespace LinearTest.Time.Structural
open Draw Test Hon Parity
open scoped Classical BigOperators

variable {r k : ℕ} {J H O : Type} [Fintype J] [Fintype H]
    (A : Hon.System r k J H) (B : Hon.Family r k O J)

def source : A.Index → Test (Hon.Native r J H)
  | .inl j => .raw (rel [(keyName none,true),(keyName j,true)]
      [(keyName j,true),(keyName none,true)])
  | .inr (.inl (a,j,s)) =>
      .raw (rel [(Hon.move a,!s),(keyName j,true),(Hon.move a,s)]
        (Test.rename keyName (Hon.rewrite a j s)))
  | .inr (.inr u) => A.extra u

def fixed (z : Bits A.time) := source A (Draw.pick (.inl none) z)

def anchor (a : Gamma) : Hon.Native r J H :=
  if h : a ∈ Set.range choose then Hon.move (.inr ⟨a,h⟩) else none

theorem move_eq (a : Hon.Mover r J H) (i : ℕ) :
    (A.roster B).move a i = Hon.translate (B.e i) (Hon.move a) := by
  cases a with
  | inl => rfl
  | inr u =>
    change reserveName A.time (H ⊕ Hon.Key (Hon.Outer r J H)) (B.plan i) u.val = _
    rw [reserveName,dif_pos u.property]
    rfl

theorem source_eq (i : ℕ) (c : A.Index) :
    (A.roster B).source i c = Hon.send (Hon.translate (B.e i)) (source A c) := by
  rcases c with j|⟨a,j,s⟩|u
  · rfl
  · rw [Draw.Plan.Roster.source,move_eq,source,Hon.send]
    simp only [rel,Test.rename,List.map_append,List.map_cons,List.map_nil,
      Test.inv,List.map_map,List.map_reverse,Function.comp_def]
    rfl
  · rfl

theorem padding (i : ℕ) : (A.pad B i).t = A.time := by
  change (B.plan i).t + A.time = A.time
  rw [B.zero i,zero_add]

def align (i : ℕ) : Bits (A.pad B i).t ≃ Bits A.time :=
  Equiv.arrowCongr (finCongr (padding A B i)) (Equiv.refl _)

private theorem pick_align {D : Type} [Fintype D] {m n : ℕ} (h : m = n)
    (a : D) (z : Bits m) :
    pick a z = pick a ((Equiv.arrowCongr (finCongr h) (Equiv.refl Bool)) z) := by
  subst n
  rfl

def sender (i : ℕ) (z : Bits (A.pad B i).t) : Test (A.pad B i).Native :=
  Hon.send (Hon.translate (B.e i)) (fixed A (align A B i z))

theorem actual_source (ℓ i : ℕ) :
    (A.presentation B ℓ).v i = Probe.internal (A.pad B i) (sender A B i) := by
  funext z
  change Draw.promote _ ((A.roster B).source i (pick (.inl none) z)) =
    Draw.promote _ (Hon.send (Hon.translate (B.e i)) (source A (pick (.inl none) (align A B i z))))
  rw [source_eq A B i,align,pick_align (padding A B i) _ z]

private theorem unsend {I N : Type} {n L : ℕ} (f : I → N) (v : Test I)
    (h : Test.Bounded n L (Hon.send f v)) : Test.Bounded n L v := by
  cases v with
  | mask l =>
    refine ⟨?_,?_⟩
    · simpa [Hon.send,Test.rename] using h.1
    · intro a ha
      have he := h.2 (Test.rename f a.1,a.2)
        (List.mem_map.mpr ⟨a,ha,rfl⟩)
      simpa [Test.rename] using he
  | _ => simpa [Hon.send,Test.Bounded,Test.rename] using h

include B in
theorem fixed_width (ℓ : ℕ) (z : Bits A.time) : Bounded k (2*A.span ℓ+3) (fixed A z) := by
  have h := (A.presentation B ℓ).bounded 0 ((align A B 0).symm z)
  rw [actual_source,Probe.internal,sender,Hon.promote_send,Equiv.apply_symm_apply] at h
  exact unsend _ _ h

include B in
theorem source_width (ℓ : ℕ) (c : A.Index) : Bounded k (2*A.span ℓ+3) (source A c) := by
  have h : Fintype.card A.Index ≤ 2^A.time := (Nat.lt_two_pow_self (n:=A.time)).le
  obtain ⟨z,rfl⟩ := Draw.pick_onto (.inl none : A.Index) h c
  exact fixed_width A B ℓ z

theorem actual_anchor (ℓ i : ℕ) (g : Gamma) :
    (A.presentation B ℓ).name i g = Hon.translate (B.e i) (anchor g) := by
  change reserveName A.time (H ⊕ Hon.Key (Hon.Outer r J H)) (B.plan i) g = _
  unfold reserveName anchor
  split <;> rfl

theorem actual_columns (ℓ p : ℕ) [Fact p.Prime] (i : ℕ)
    (d : Fin (Encode.span p (Encode.fullWidth (A.pad B i))))
    (z : Bits (Encode.fullWidth (A.pad B i))) :
    Encode.translate (Encode.symbol (Encode.alphabet (A.pad B i) p) d)
      ((A.presentation B ℓ).tests i z) =
    Probe.columns (A.pad B i) (fun g => Hon.translate (B.e i) (anchor g))
      (sender A B i) d.val z := by
  rw [Draw.Plan.Presentation.tests,actual_source]
  have he : (A.presentation B ℓ).name i =
      fun g => Hon.translate (B.e i) (anchor g) := funext (actual_anchor A B ℓ i)
  rw [he]
  exact Probe.symbols_ok _ _ _ _ _ _

/-- Every strategy of this very verifier has the same score in the
two-scan conversion. The width hypothesis is only on the fixed list of
chart moves. The cost of producing the input columns is separate. -/
theorem score (ℓ p : ℕ) [Fact p.Prime] (i : ℕ) {F : Finset (Fin r → ℤ)}
    (hF : (A.pad B i).Fixed F) (hℓ : Draw.width F ≤ ℓ)
    (S : Game.Strategy ((A.presentation B ℓ).verifier p i)) :
    let P := A.pad B i
    let D := A.presentation B ℓ
    (𝔼 x : Encode.tape p (Encode.fullWidth P) k (2*A.span ℓ+3), 𝔼 c,
      Encode.interpreted p (Encode.alphabet P p) (D.tests i) (D.y i) S ((Encode.ordered p _ _).symm x)
        (Encode.output p (Encode.alphabet P p) (D.tests i) (D.y i)
          (P.full_bounded (D.name i) (D.v i) hF (hℓ.trans (A.le_span ℓ)) (D.bounded i)) x) c) =
      Game.score S :=
  Encode.full_score (A.pad B i) p ((A.presentation B ℓ).name i) ((A.presentation B ℓ).v i)
    ((A.presentation B ℓ).y i) hF (hℓ.trans (A.le_span ℓ)) ((A.presentation B ℓ).bounded i) S

end LinearTest.Time.Structural
