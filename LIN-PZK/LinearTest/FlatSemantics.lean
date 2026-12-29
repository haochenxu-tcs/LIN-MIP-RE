import LinearTest.Flat
import LinearTest.GramGame

/-!
# Correctness of the bounded-index checker for P §6

All sums in the numerical test are transported to finite matrix and
question/answer indices. The row and variable identifiers are unchanged.
The correspondence retains the multiplicities of the tape distribution,
the row-dependent number of answers and the conditional incident law.
-/
noncomputable section
namespace LinearTest.Flat
open Matrix Finset Game
open scoped Matrix Kronecker BigOperators

variable {G : LCS} {T : Table}

/-- Read finite factor matrices from a single numerical assignment. -/
def factors (h : Fits G T) (d e : ℕ) (D : Data) : GramGame.Factors G d e where
  state i j := D.state i.1.val i.2.val j.1.val j.2.val
  alice r a i j := D.alice r.val (h.ans r a).val i.val j.val
  bob j b i k := D.bob j.val b i.val k.val

section Transport
variable {α D : Type} [Fintype D] {n : ℕ}

theorem nat_sum [AddCommMonoid α] (e : D ≃ Fin n) (f : ℕ → α) (g : D → α)
    (h : ∀ i, f (e i).val = g i) : ∑ i ∈ range n, f i = ∑ i, g i := by
  rw [← Fin.sum_univ_eq_sum_range]
  exact (Fintype.sum_equiv e g (fun i => f i.val) (fun i => (h i).symm)).symm

theorem nat_mean (e : D ≃ Fin n) (f : ℕ → ℝ) (g : D → ℝ)
    (h : ∀ i, f (e i).val = g i) : (n : ℝ)⁻¹ * (∑ i ∈ range n, f i) = 𝔼 i, g i := by
  rw [nat_sum e f g h, Fintype.expect_eq_sum_div_card, Fintype.card_congr e, Fintype.card_fin, div_eq_inv_mul]

omit [Fintype D] in
theorem nat_all (e : D ≃ Fin n) (f : ℕ → Prop) (g : D → Prop)
    (h : ∀ i, f (e i).val ↔ g i) : (∀ i < n, f i) ↔ ∀ i, g i := by
  constructor
  · exact fun h₁ i => (h i).mp (h₁ _ (e i).isLt)
  · intro h₁ j hj
    have H := (h _).mpr (h₁ (e.symm ⟨j,hj⟩))
    rwa [Equiv.apply_symm_apply] at H
end Transport

/-- Restrict a matrix to the physical indices of a factor. -/
def restrictBlock (d : ℕ) (A : Block) : Matrix (Fin d) (Fin d) ℂ := fun i j => A i.val j.val

theorem gram_entry (d : ℕ) (A : Block) (i j : Fin d) :
    gram d A i.val j.val = GramGame.gram (restrictBlock d A) i j := by
  rw [gram, GramGame.gram, Matrix.mul_apply]
  exact nat_sum (Equiv.refl (Fin d)) _ _ (fun _ => rfl)

variable (h : Fits G T) (d e : ℕ) (D : Data)

/-- The product index for the state is ordered Alice first, Bob second. -/
theorem state_entry (i k : Fin d) (j l : Fin e) :
    rho d e D i.val j.val k.val l.val =
      GramGame.gram (factors h d e D).state (i,j) (k,l) := by
  rw [rho, GramGame.gram, Matrix.mul_apply, Fintype.sum_prod_type]
  apply nat_sum (Equiv.refl (Fin d))
  intro u
  exact nat_sum (Equiv.refl (Fin e)) _ _ (fun _ => rfl)

theorem trace_eq : tr d e D = GramGame.tr (factors h d e D) := by
  rw [tr, GramGame.tr, Matrix.trace, Fintype.sum_prod_type]
  apply congrArg Complex.re
  apply nat_sum (Equiv.refl (Fin d))
  intro i
  apply nat_sum (Equiv.refl (Fin e))
  intro j
  exact state_entry h d e D i i j j

/-- One unnormalized Born term, including both Gram factors. -/
theorem born_eq (A B : Block) :
    born d e D A B =
      (GramGame.gram (factors h d e D).state *
        (GramGame.gram (restrictBlock d A) ⊗ₖ GramGame.gram (restrictBlock e B))).trace.re := by
  rw [born, Matrix.trace, Fintype.sum_prod_type]
  apply congrArg Complex.re
  apply nat_sum (Equiv.refl (Fin d))
  intro i
  apply nat_sum (Equiv.refl (Fin e))
  intro j
  rw [Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  apply nat_sum (Equiv.refl (Fin d))
  intro k
  apply nat_sum (Equiv.refl (Fin e))
  intro l
  simp only [Equiv.refl_apply, Matrix.kronecker_apply, state_entry h d e D, gram_entry]

theorem alice_rest (r : Fin G.rows) (i j : Fin d) :
    ar T d D r.val i.val j.val = Slack.rest ((factors h d e D).alice r) i j := by
  rw [ar, Slack.rest, Matrix.sub_apply, Matrix.one_apply, Matrix.sum_apply]
  congr 1
  · simp only [Fin.val_inj]
  · apply nat_sum (h.ans r)
    intro a
    exact gram_entry d _ i j

theorem bob_rest (v : Fin G.vars) (i j : Fin e) :
    br e D v.val i.val j.val = Slack.rest ((factors h d e D).bob v) i j := by
  rw [br, Slack.rest, Matrix.sub_apply, Matrix.one_apply, Matrix.sum_apply]
  congr 1
  · simp only [Fin.val_inj]
  · exact sum_congr rfl (fun b _ => gram_entry e (D.bob v.val b) i j)

theorem good_iff {α : Type} [Fintype α] {k : ℕ} (A : Block)
    (M : α → Matrix (Fin k) (Fin k) ℂ)
    (hm : ∀ i j : Fin k, A i.val j.val = Slack.rest M i j) :
    good k A ↔ Slack.Good M := by
  unfold good Slack.Good
  apply nat_all (Equiv.refl (Fin k))
  intro i
  simp only [Equiv.refl_apply, hm]
  apply iff_of_eq
  congr 1
  apply nat_sum (Equiv.refl (Fin k))
  intro j
  simp only [Equiv.refl_apply, hm, Fin.val_inj]


/-- The outer sum is over tapes, including repeats of the same row.
The inner average uses the arity of this particular row. -/
theorem score_eq : score T d e D = GramGame.score (factors h d e D) := by
  rw [score, GramGame.score]
  apply nat_mean h.tape
  intro t
  rw [h.draw, row, h.arity]
  apply nat_mean (Equiv.refl (Fin (G.arity (G.draw t))))
  intro i
  rw [incident]
  apply nat_sum (h.ans (G.draw t))
  intro a
  apply sum_congr rfl
  intro b _
  rw [Equiv.refl_apply, h.accept, h.port]
  split
  · exact born_eq h d e D _ _
  · rfl

/-- The strict inequalities in the bounded-index numerical checker are
equivalent to the Gram-matrix test, without any restriction on q. -/
theorem pass_iff {G : LCS} {T : Table} (h : Fits G T) (q : ℝ)
    (d e : ℕ) (D : Data) :
    Pass T q d e D ↔ GramGame.Pass q (factors h d e D) := by
  rw [Pass, GramGame.Pass, h.rows, h.vars, trace_eq h d e D, score_eq h d e D]
  refine and_congr ?_ (and_congr ?_ Iff.rfl)
  · apply nat_all (Equiv.refl (Fin G.rows))
    intro r
    exact good_iff _ _ (alice_rest h d e D r)
  · apply nat_all (Equiv.refl (Fin G.vars))
    intro v
    exact good_iff _ _ (bob_rest h d e D v)

end LinearTest.Flat
