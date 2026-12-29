import Recovery.TimeTests

/-! # Agreement with Test.game for every finite-dimensional strategy

The two inverse name maps occur only in the comparison with the abstract
strategy. The verifier prints a tagged word occurrence for Alice, and one
column word for Bob. It uses the first two output bits for the shape and
right-hand side. The two incident coins and the answer code are graded by
the fixed table of TimeCoins.
-/
noncomputable section
namespace LinearTest.Time.Encode
open Parity Names Game Finset
open scoped BigOperators

variable {A I : Type} [Fintype A] [Fintype I] {n L t : ℕ} (p : ℕ) [Fact p.Prime]

abbrev tape (p t n L : ℕ) [Fact p.Prime] := Fields (span p t) (WordGame.bits (cap p n L))

abbrev answer (A : Type) (p t n L : ℕ) [Fact p.Prime] :=
  Bus (Out (Var (Ref A p) Bool (cap p n L))) (span p t)

variable (φ : I ↪ Bus A (span p t)) (v : Bits t → Test I)
    (h : ∀ z, Test.Bounded n L (v z)) (y : I)

omit [Fintype A] in
theorem as_parity (n L : ℕ) :
    Test.game p n L v y =
    parityGame (WordGame.bits (cap p n L)) (cap p n L) (reflection p v y) (phasePin p I t n L) :=
  rfl

/-- Interpret the physical messages in an arbitrary strategy of Test.game.
x is the occurrence in the original enumeration, and r contains the actual
shape, sign and all four encoded ports computed by the conversion. -/
def interpreted (S : Strategy (Test.game p n L v y)) (x : tape p t n L)
    (r : answer A p t n L) (c : Digits 2) : ℝ :=
  let a := r 0
  let i : RowKey (span p t) (WordGame.bits (cap p n L)) :=
    if a.1 then .inr a.2.1 else .inl (x.1,x.2.1)
  let str := fun k => (r k).2.2 (column (r k).1 c)
  let w := reflection p v y
  let pin := phasePin p I t n L
  let u := injectLetter p (Nat.succ_pos _) φ
  let decode := Function.invFun (bobName u (orderTape p t).toEmbedding (L:=cap p n L))
  win S.state
    (S.alice (row (lists w (cap p n L)) pin (WordGame.bits (cap p n L)) (good w) i))
    (S.bob (RowGame.idx _ (decode str)))
    (fun z d => grade a.1 a.2.1 c (pad z) d)

theorem converted_score (S : Strategy (Test.game p n L v y)) :
    (𝔼 x : tape p t n L, 𝔼 c,
      interpreted p φ v y S ((ordered p _ t).symm x) (output p φ v y h x) c) = score S := by
  let u := injectLetter p (Nat.succ_pos _) φ
  let q := orderTape p t
  let hw := reflection_bound p v h y
  let pin := phasePin p I t n L
  have e := output_score u q (Nat.succ_pos _) (reflection p v y) hw pin
    (b:=WordGame.bits (cap p n L)) S
  refine Eq.trans ?_ e
  symm
  apply Fintype.expect_equiv (ordered p _ t)
  intro x
  rw [Equiv.symm_apply_apply,output_ok]
  rfl

omit [Fintype I] in
theorem converted_time (x : tape p t n L) :
    ((conversion p A n L (WordGame.bits (cap p n L))).execute _ (feed p φ v y h x)).2 =
      2*(span p t+1) + 2*(span p t+1) := by
  rw [Program.execute_spec]
  rfl

end LinearTest.Time.Encode
