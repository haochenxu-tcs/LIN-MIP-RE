import Convert
import TapeRecordModels

/-! Exact coupling of the local conversion with every row and port of
the compiled parity game. The equivalences and inverse maps below are
used solely for comparing the two probability spaces. -/

noncomputable section
namespace PZK.Convert
open LinearTest LinearTest.Time LinearTest.Time.Encode LinearTest.Parity LinearTest.Names
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 650000
set_option Elab.async false

variable (p : ℕ) [Fact p.Prime] {A I : Type} {t n L : ℕ} [Fintype A] [Fintype I]
  (φ : I ↪ Bus A (span p t)) (v : Bits t → Test I) (y : I)
  (h : ∀ z, Test.Bounded n L (v z))

def underlying (t n L : ℕ) : Bits (t + TestCost.extra p n L) ≃ tape p t n L :=
  (tapeEquiv p t n L).trans (ordered p _ t).symm

def coins (n L : ℕ) :
    Bits (t + TestCost.extra p n L) ≃ Bits (Test.game p n L v y).tape :=
  (underlying p t n L).trans (reindex _ _)

omit [Fintype I] in
theorem readout (x : Bits (t + TestCost.extra p n L)) :
    onBits p φ v y h x = run p φ v y h (ordered p _ t (underlying p t n L x)) := by
  simp only [onBits,underlying,Equiv.trans_apply,Equiv.apply_symm_apply]

theorem row_exact (x z : Bits (t + TestCost.extra p n L)) :
    (onBits p φ v y h x).name = (onBits p φ v y h z).name ↔
      (Test.game p n L v y).draw (coins p v y n L x) =
      (Test.game p n L v y).draw (coins p v y n L z) := by
  rw [readout,readout,name_at,name_at,(idMap _).injective.eq_iff]
  exact ticket_exact _ _ _ (good (reflection p v y)) _ _

abbrev V (I : Type) (p t n L : ℕ) [Fact p.Prime] :=
  Var (Ref I p) (Bits (span p t)) (cap p n L)

omit [Fintype A] in
theorem abstract_row (x : tape p t n L) :
    let G := Test.game p n L v y
    let i := G.draw (reindex _ _ x)
    let r := printedAt p v y x
    ∃ h : G.arity i = 1 ∨ G.arity i = 4,
      r.single = decide (G.arity i = 1) ∧ r.rhs = G.rhs i ∧
      ∀ c, RowGame.idx (V I p t n L) (r.bob c) = G.port i (incident h c) := by
  have hr := printed_ok (terms p v y n L) (phasePin p I t n L)
    (WordGame.bits (cap p n L)) (good (reflection p v y)) (sampled p v y x)
  dsimp only [sampled] at hr
  rw [← fields_draw] at hr
  exact hr

private theorem incident_onto {n : ℕ} (hn : n = 1 ∨ n = 4) (i : Fin n) :
    ∃ c, incident hn c = i := by
  rcases hn with rfl | rfl
  · exact ⟨fun _ => false, Subsingleton.elim _ _⟩
  · refine ⟨(Flat.bitsEquiv 2).symm i,?_⟩
    apply Fin.ext
    change read ((Flat.bitsEquiv 2).symm i) = i.val
    rw [read_bits,Equiv.apply_symm_apply]

abbrev lhs (n L : ℕ) (x : Bits (t + TestCost.extra p n L)) :=
  (Test.game p n L v y).draw (coins p v y n L x)

theorem descriptor (x : Bits (t + TestCost.extra p n L)) :
    let G := Test.game p n L v y
    let r := onBits p φ v y h x
    let a := lhs p v y n L x
    r.arity = G.arity a ∧ r.rhs = G.rhs a ∧
      ∀ i : Fin (G.arity a), r.label ⟨i.val%4,Nat.mod_lt _ (by decide)⟩ =
        encoded p φ n L ((RowGame.idx (V I p t n L)).symm (G.port a i)) := by
  dsimp only
  rw [readout]
  obtain ⟨hn,hs,hr,hp⟩ := abstract_row p v y (underlying p t n L x)
  obtain ⟨hu,hv,hw⟩ := fields_at p φ v y h (underlying p t n L x)
  refine ⟨?_,hv.trans hr,?_⟩
  · rw [TapeRecord.arity,hu,hs]
    have hh {a : ℕ} (ha : a = 1 ∨ a = 4) : (if decide (a = 1) then 1 else 4) = a := by
      rcases ha with rfl|rfl <;> rfl
    exact hh hn
  · intro i
    obtain ⟨c,rfl⟩ := incident_onto hn i
    rw [hw]
    apply congrArg (encoded p φ n L)
    have hu {a : ℕ} (ha : a = 1 ∨ a = 4) :
        (⟨(incident ha c).val % 4,Nat.mod_lt _ (by decide)⟩ : Fin 4) =
        column (decide (a = 1)) c := by
      apply Fin.ext
      exact Nat.mod_eq_of_lt (column (decide (a = 1)) c).isLt
    rw [hu]
    erw [← hs]
    exact (Equiv.eq_symm_apply _).mpr (hp c)

def models (h : ∀ z, Test.Bounded n L (v z)) :
    TapeRecord.Models (onBits p φ v y h) (Test.game p n L v y) where
  e := coins p v y n L
  row := row_exact p φ v y h
  arity x := (descriptor p φ v y h x).1
  rhs x := (descriptor p φ v y h x).2.1
  port x z i j := by
    rw [(descriptor p φ v y h x).2.2 i,(descriptor p φ v y h z).2.2 j,
      (encoded _ _ _ _).injective.eq_iff,(RowGame.idx _).symm.injective.eq_iff]

end PZK.Convert
