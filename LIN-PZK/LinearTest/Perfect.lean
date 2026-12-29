import LinearTest.Unrestricted
import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# Attained perfection and exact operator solutions

At zero loss every residual on the image of the tape sampler vanishes.
An unreachable row may impose a contradictory equation, so the precise
equivalence only restricts the rows which occur on a tape.
-/
noncomputable section
namespace LinearTest.Game

open Matrix Finset
open scoped Matrix BigOperators

variable {G : LCS} {d : ℕ}

/-- One reflection per variable, with all the equations on the actual support. -/
structure SampledSolution (G : LCS) (d : ℕ) where
  R : Fin G.vars → Matrix (Fin d) (Fin d) ℂ
  refl : ∀ j, Measurement.Reflection (R j)
  comm : ∀ r, r ∈ Set.range G.draw → ∀ i j,
    R (G.port r i) * R (G.port r j) = R (G.port r j) * R (G.port r i)
  prod : ∀ r, r ∈ Set.range G.draw →
    Measurement.product (fun i => R (G.port r i)) = Measurement.signed (G.rhs r) 1

section Extract

variable {n : Type} [Fintype n] [DecidableEq n]
attribute [local instance] Matrix.frobeniusNormedAddCommGroup

private theorem sep (hn : 0 < Fintype.card n) {U V : unitaryGroup n ℂ}
    (h : HS.dist₂ U V ^ 2 ≤ 0) : U.val = V.val := by
  have hz := sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _))
  have hp : 0 < Real.sqrt (Fintype.card n : ℝ) := by positivity
  rw [HS.dist₂, div_eq_zero_iff] at hz
  exact sub_eq_zero.mp (norm_eq_zero.mp (hz.resolve_right hp.ne'))

private theorem herm {U : unitaryGroup n ℂ} (hu : U * U = 1) :
    U.valᴴ = U.val := by
  have hh : U.valᴴ * U.val = 1 := U.property.1
  have h₂ : U.val * U.val = 1 := congrArg Subtype.val hu
  calc
    _ = U.valᴴ * (U.val * U.val) := by rw [h₂, Matrix.mul_one]
    _ = U.val := by rw [← Matrix.mul_assoc, hh, Matrix.one_mul]

private theorem product_reindex (f : n ≃ Fin d) {k : ℕ} (R : Fin k → Matrix n n ℂ) :
    Measurement.product (fun i => reindexAlgEquiv ℂ ℂ f (R i)) =
      reindexAlgEquiv ℂ ℂ f (Measurement.product R) := by
  induction k with
  | zero => simp [Measurement.product]
  | succ k ih => rw [Measurement.product, Measurement.product, ih, map_mul]

theorem sampled_of_attained (ha : attained G) :
    ∃ d : ℕ, 0 < d ∧ Nonempty (SampledSolution G d) := by
  obtain ⟨S, hs⟩ := ha
  obtain ⟨n, fn, dn, hn, U, e, hu, hr, he⟩ := Rows.lemma_3_2 S
  simp only [hs, sub_self, Real.sqrt_zero, mul_zero] at he
  have hnne (r) : 0 ≤ e r := (sq_nonneg _).trans (hr r).1
  have hz (r) (h : r ∈ Set.range G.draw) : e r ≤ 0 := by
    obtain ⟨t, rfl⟩ := h
    have hsum : e (G.draw t) ≤ ∑ z, e (G.draw z) :=
      single_le_sum (fun i _ => hnne (G.draw i)) (mem_univ t)
    rw [← Fintype.card_mul_expect] at hsum
    exact hsum.trans (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) he)
  let f := Fintype.equivFin n
  let ρ := reindexAlgEquiv ℂ ℂ f
  refine ⟨Fintype.card n, hn, ⟨⟨fun j => ρ (U j).val, ?_, ?_, ?_⟩⟩⟩
  · intro j
    constructor
    · exact congrArg ρ (herm (hu j))
    · have h : (U j).val * (U j).val = 1 := congrArg Subtype.val (hu j)
      rw [← map_mul, h, map_one]
  · intro r h i j
    rw [← map_mul, ← map_mul]
    exact congrArg ρ (sep hn (((hr r).2 i j).trans (hz r h)))
  · intro r h
    have hp := sep hn ((hr r).1.trans (hz r h))
    rw [Rows.word_product] at hp
    rw [product_reindex f (fun i => (U (G.port r i)).val), hp]
    cases G.rhs r
    · exact map_one ρ
    · exact (map_neg ρ 1).trans (congrArg Neg.neg (map_one ρ))

end Extract

theorem sampled_attained (A : SampledSolution G d) [NeZero d] : attained G := by
  classical
  have fam (r) (h : r ∈ Set.range G.draw) :
      Measurement.RowFamily (fun i => A.R (G.port r i)) :=
    ⟨fun i => A.refl _, A.comm r h⟩
  let alice : ∀ r, POVM (Fin d) (Answer G r) := fun r =>
    if h : r ∈ Set.range G.draw then asPOVM (Measurement.joint_pvm (fam r h))
    else asPOVM (Measurement.joint_pvm (R := fun _ : Fin (G.arity r) => (1 : Matrix (Fin d) (Fin d) ℂ))
      ⟨fun _ => ⟨conjTranspose_one, Matrix.one_mul _⟩, fun _ _ => rfl⟩)
  let bob := fun j => asPOVM (Measurement.bob_pvm (A.refl j))
  let S : Strategy G := ⟨d, d, Nat.pos_of_ne_zero (NeZero.ne d), Nat.pos_of_ne_zero (NeZero.ne d),
    bell (Fin d), alice, bob⟩
  have hwin (r) (h : r ∈ Set.range G.draw) (i : Fin (G.arity r)) :
      win (bell (Fin d)) (alice r) (bob (G.port r i)) (accepts (G := G) r i) = 1 := by
    simp only [alice, dif_pos h, bob]
    refine Eq.trans ?_ (Measurement.perfect_score (fam r h) (A.prod r h) i)
    unfold win Measurement.score
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    rw [bell_born]
    simp [accepts, parity_eq]
  have ht (t) : rowWin S (G.draw t) = 1 := by
    haveI : NeZero (G.arity (G.draw t)) := ⟨(G.positive _).ne'⟩
    change (𝔼 i, win (bell (Fin d)) (alice (G.draw t)) (bob (G.port (G.draw t) i))
      (accepts (G := G) (G.draw t) i)) = 1
    simp only [hwin (G.draw t) ⟨t,rfl⟩, Fintype.expect_const]
  exact ⟨S, by simp only [score, ht, Fintype.expect_const]⟩

theorem attained_iff_sampled :
    attained G ↔ ∃ d : ℕ, 0 < d ∧ Nonempty (SampledSolution G d) := by
  refine ⟨sampled_of_attained, ?_⟩
  rintro ⟨d, hd, ⟨A⟩⟩
  haveI : NeZero d := ⟨hd.ne'⟩
  exact sampled_attained A

/-- If every row can be sampled, the full operator system is equivalent to
attained perfection in arbitrary finite tensor-product strategies. -/
theorem attained_iff_operator (hs : Function.Surjective G.draw) :
    attained G ↔ ∃ d : ℕ, 0 < d ∧ Nonempty (OperatorSolution G d) := by
  constructor
  · intro h
    obtain ⟨d, hd, ⟨A⟩⟩ := sampled_of_attained h
    exact ⟨d, hd, ⟨⟨A.R, A.refl, fun r => A.comm r (hs r), fun r => A.prod r (hs r)⟩⟩⟩
  · rintro ⟨d, hd, ⟨A⟩⟩
    haveI : NeZero d := ⟨hd.ne'⟩
    exact operator_attained A

end LinearTest.Game
