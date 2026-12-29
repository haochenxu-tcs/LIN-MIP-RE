import Recovery.TimeCoins
import LinearTest.RowGame

/-! # Explicit row draws, identifiers and grading

The implementation uses the word tape itself and the binary slot for
a list occurrence. A singleton uses only its sign tag. Bob sees a single
optional variable. Neither output needs the arbitrary enumeration used by
the abstract LCS. The equivalences below are used only to prove that
the law is unchanged, for every finite-dimensional strategy.
-/
namespace LinearTest.Time
open Parity Game Finset
open scoped BigOperators

abbrev Fields (t b : ℕ) := Bits t × Digits b × Bool × Bool
abbrev RowKey (t b : ℕ) := (Bits t × Digits b) ⊕ Bool

variable {t b : ℕ} {V : Type} (l : Bits t → List (Triple V)) (j : Option V)

/-- The two singleton branches share the same positive pin when j is absent. -/
def ticket (x : Fields t b) : RowKey t b :=
  if x.2.2.1 then
    if read x.2.1 < (l x.1).length then .inl (x.1,x.2.1) else .inr false
  else .inr (x.2.2.2 && j.isSome)

def expandKey : RowKey t b → RowGame.Θ l
  | .inl (z,a) =>
    if h : read a < (l z).length then .inl ⟨z,⟨read a,h⟩⟩ else .inr false
  | .inr p => .inr p

def compressKey (b : ℕ) : RowGame.Θ l → RowKey t b
  | .inl ⟨z,i⟩ => .inl (z,fun k => i.val.testBit k.val)
  | .inr p => .inr p

theorem key_roundtrip (x : Fields t b) :
    compressKey l b (expandKey l (ticket l j x)) = ticket l j x := by
  rcases x with ⟨z,a,p,q⟩
  have h : (fun k : Fin b => (read a).testBit k.val) = a := funext (read_bit a)
  cases p <;> by_cases hs : read a < (l z).length <;>
    simp only [ticket,hs,ite_true,ite_false,Bool.false_eq_true,expandKey,dif_pos,dif_neg,
      compressKey,h]

structure Printed (V : Type) where
  single : Bool
  rhs : Bool
  ports : Fin 4 → Option V

def display : RowGame.Θ l → Printed V
  | .inl ⟨z,i⟩ =>
    let r := (l z).get i
    ⟨false,false,![some r.1,some r.2.1,some r.2.2,none]⟩
  | .inr p => ⟨true,p && j.isSome,fun _ => if p then j else none⟩

def printed (s : RowKey t b) : Printed V := display l j (expandKey l s)

def Printed.bob (r : Printed V) (coin : Digits 2) := r.ports (column r.single coin)

def Printed.grade (r : Printed V) (coin : Digits 2) (a : Digits 4) (b : Bool) :=
  Time.grade r.single r.rhs coin a b

noncomputable section

def reindex (t b : ℕ) : Fields t b ≃ Bits (t+b+2) :=
  (Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr
    ((Flat.bitsEquiv b).trans (slot b).symm) (Equiv.refl _))).trans (RowGame.tape t b).symm

variable [Fintype V] (b : ℕ) (good : RowGame.Good l)

def row (s : RowKey t b) : Fin (RowGame.game b l j good).rows := RowGame.θ l (expandKey l s)

theorem fields_draw (x : Fields t b) :
    (RowGame.game b l j good).draw (reindex t b x) = row l j b good (ticket l j x) := by
  rcases x with ⟨z,a,p,q⟩
  change (RowGame.game b l j good).draw
    ((RowGame.tape t b).symm (z,(slot b).symm (Flat.bitsEquiv b a),p,q)) = _
  rw [RowGame.draw_fields,Equiv.apply_symm_apply,← read_bits]
  cases p <;> cases q <;> by_cases h : read a < (l z).length <;>
    simp [h,ticket,row,expandKey,RowGame.pick,RowGame.atRow,RowGame.pin,RowGame.zero]
  all_goals cases j <;> rfl

/-- Different sampled identifiers cannot silently identify distinct
Alice questions, or split a question according to unused random bits. -/
theorem ticket_exact (x y : Fields t b) :
    ticket l j x = ticket l j y ↔
    (RowGame.game b l j good).draw (reindex t b x) =
      (RowGame.game b l j good).draw (reindex t b y) := by
  rw [fields_draw,fields_draw]
  constructor
  · exact congrArg (row l j b good)
  · intro h
    have he := (RowGame.θ l).injective h
    simpa only [key_roundtrip] using congrArg (compressKey l b) he

theorem printed_ok (s : RowKey t b) :
    let G := RowGame.game b l j good
    let i := row l j b good s
    let r := printed l j s
    ∃ h : G.arity i = 1 ∨ G.arity i = 4,
      r.single = decide (G.arity i = 1) ∧ r.rhs = G.rhs i ∧
      ∀ c, RowGame.idx V (r.bob c) = G.port i (incident h c) := by
  let P := fun (n : ℕ) (v : Fin n → Fin (Fintype.card (Option V))) (rhs : Bool) =>
    ∃ h : n = 1 ∨ n = 4, (printed l j s).single = decide (n = 1) ∧
      (printed l j s).rhs = rhs ∧ ∀ c, RowGame.idx V ((printed l j s).bob c) = v (incident h c)
  apply (RowGame.transfer b l j good P (expandKey l s)).mpr
  unfold P printed
  cases expandKey l s with
  | inl p =>
    rcases p with ⟨z,i⟩
    refine ⟨Or.inr rfl,rfl,rfl,?_⟩
    intro c
    change RowGame.idx V ((display l j (.inl ⟨z,i⟩)).ports (column false c)) =
      RowGame.ports ((l z).get i) (column false c)
    generalize column false c = k
    fin_cases k <;> rfl
  | inr p => exact ⟨Or.inl rfl,rfl,rfl,fun _ => rfl⟩

def tested (S : Strategy (RowGame.game b l j good)) (x : Fields t b) (c : Digits 2) : ℝ :=
  let s := ticket l j x
  let r := printed l j s
  win S.state (S.alice (row l j b good s)) (S.bob (RowGame.idx V (r.bob c)))
    (fun a d => r.grade c (pad a) d)

theorem fields_score (S : Strategy (RowGame.game b l j good)) :
    (𝔼 x, 𝔼 c, tested l j b good S x c) = score S := by
  unfold score
  apply Fintype.expect_equiv (reindex t b)
  intro x
  rw [fields_draw]
  obtain ⟨h,hs,hr,hp⟩ := printed_ok l j b good (ticket l j x)
  rw [← row_fieldPayoff _ _ h]
  apply expect_congr rfl
  intro c _
  dsimp only [tested,Printed.grade,fieldPayoff]
  rw [hp,hs,hr]

end
end LinearTest.Time
