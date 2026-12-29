import Recovery.TimeGame
import TestCost
import TapeRecord

/-!
# Finite-state parity conversion with typed local output

The input is a bounded native test, represented column by column over
a fixed alphabet. The program buffers its output. The row name keeps
the physical (unpermuted) occurrence tape and slot for a triple. A
singleton uses just the sign tag. All four variable identifiers are
printed together. No enumeration of the growing alphabets is used.
-/

namespace PZK.Convert
open LinearTest LinearTest.Time LinearTest.Time.Encode LinearTest.Parity LinearTest.Names
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 500000
set_option Elab.async false

def split (a b : ℕ) : Bits (a+b) ≃ Bits a × Bits b :=
  (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl Bool)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)

def pair : Bits 2 ≃ Bool × Bool where
  toFun z := (z 0,z 1)
  invFun z := ![z.1,z.2]
  left_inv z := by funext i; fin_cases i <;> rfl
  right_inv _ := rfl

def unpack (a b : ℕ) : Bits (a+b+2) ≃ Fields a b :=
  (split (a+b) 2).trans ((Equiv.prodCongr (split a b) pair).trans (Equiv.prodAssoc _ _ _))

variable (p : ℕ) [Fact p.Prime] {A I : Type} {t n L : ℕ}

abbrev rowType (p t n L : ℕ) [Fact p.Prime] :=
  RowKey (span p t) (WordGame.bits (cap p n L))

abbrev cellType (A : Type) (p n L : ℕ) :=
  Option (Var (Ref A p) Bool (cap p n L))

abbrev columnType (A : Type) (p t n L : ℕ) [Fact p.Prime] :=
  Bus (cellType A p n L) (span p t)

def collect {m b : ℕ} {S : Type} (hm : 0 < m)
    (x : Fields m b) (out : Bus (Bool × Bool × (Fin 4 → S)) m) :
    TapeRecord (RowKey m b) (Bus S m) where
  name := if (out ⟨0,hm⟩).1 then .inr (out ⟨0,hm⟩).2.1 else .inl (x.1,x.2.1)
  label i k := (out k).2.2 i
  single := (out ⟨0,hm⟩).1
  rhs := (out ⟨0,hm⟩).2.1

def execute {m b : ℕ} {R S : Type} (hm : 0 < m)
    (P : Program R (Bool × Bool × (Fin 4 → S))) (x : Fields m b) (a : Bus R m) :
    TapeRecord (RowKey m b) (Bus S m) × ℕ :=
  let u := P.execute m a
  (collect hm x (Program.contents u.1),u.2)

noncomputable section

def tapeEquiv (t n L : ℕ) : Bits (t + TestCost.extra p n L) ≃ tape p t n L :=
  let e : t + TestCost.extra p n L = span p t + WordGame.bits (cap p n L) + 2 := by
    simp only [TestCost.extra,span,slots,cap,Nat.mul_one,Nat.add_assoc]
  (Equiv.arrowCongr (finCongr e) (Equiv.refl Bool)).trans (unpack _ _)

variable [Fintype A] (φ : I ↪ Bus A (span p t)) (v : Bits t → Test I) (y : I)
  (h : ∀ z, Test.Bounded n L (v z))

def run (h : ∀ z, Test.Bounded n L (v z)) (x : tape p t n L) :
    TapeRecord (rowType p t n L) (columnType A p t n L) :=
  (execute (Nat.succ_pos _) (conversion p A n L (WordGame.bits (cap p n L)))
    x (feed p φ v y h x)).1

def onBits (h : ∀ z, Test.Bounded n L (v z)) (x : Bits (t + TestCost.extra p n L)) :=
  run p φ v y h (tapeEquiv p t n L x)

theorem clock (x : tape p t n L) :
    (execute (Nat.succ_pos _) (conversion p A n L (WordGame.bits (cap p n L)))
      x (feed p φ v y h x)).2 = 4 * (span p t+1) := by
  rw [execute]
  dsimp only
  rw [converted_time]
  omega

def idMap {m b : ℕ} (e : Bits m ≃ Bits m) : RowKey m b ≃ RowKey m b :=
  Equiv.sumCongr (Equiv.prodCongr e (Equiv.refl _)) (Equiv.refl _)

abbrev terms (n L : ℕ) := lists (reflection p v y) (cap p n L)

abbrev sampled (x : tape p t n L) :=
  ticket (terms p v y n L) (phasePin p I t n L) x

abbrev printedAt (x : tape p t n L) :=
  printed (terms p v y n L) (phasePin p I t n L) (sampled p v y x)

def encoded (n L : ℕ) : Option (Var (Ref I p) (Bits (span p t)) (cap p n L)) ↪
    columnType A p t n L where
  toFun := bobName (injectLetter p (Nat.succ_pos _) φ) (orderTape p t).toEmbedding
  inj' := bobName_exact _ _ (Nat.succ_pos _)

theorem run_eq (x : tape p t n L) :
    run p φ v y h x = collect (Nat.succ_pos _) x (output p φ v y h x) := rfl

theorem name_at (x : tape p t n L) :
    (run p φ v y h (ordered p _ t x)).name = idMap (orderTape p t) (sampled p v y x) := by
  rw [run_eq,output_ok]
  let u := injectLetter p (Nat.succ_pos _) φ
  let ψ := orderTape p t
  let w := reflection p v y
  let hw := reflection_bound p v h y
  let j := phasePin p I t n L
  change _ = idMap ψ (ticket (lists w _) j x)
  rw [← alice_ok u ψ (Nat.succ_pos _) w hw j x]
  unfold aliceKey collect
  dsimp only
  split <;> rfl

theorem fields_at (x : tape p t n L) :
    let r := run p φ v y h (ordered p _ t x)
    let u := printedAt p v y x
    r.single = u.single ∧ r.rhs = u.rhs ∧ ∀ i, r.label i = encoded p φ n L (u.ports i) := by
  dsimp only
  rw [run_eq,output_ok]
  refine ⟨?_,?_,?_⟩
  · simp only [collect,signal_ok,send,out]
  · simp only [collect,signal_ok,send,out]
  · intro i
    funext k
    simp only [collect,signal_ok,send,out]
    rfl

end
end PZK.Convert
