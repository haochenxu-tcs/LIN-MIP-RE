import LinearTest.Game

/-!
# Renumbering finite matrix coordinates

The reference type for strategies uses `Fin` on each factor. Transporting a
density matrix and both POVMs along basis permutations preserves all Born
probabilities simultaneously, and hence every incidence score.
-/
noncomputable section
namespace PZK.Projective
open LinearTest.Game Matrix Finset
open scoped Matrix ComplexOrder Kronecker

variable {m n X Y : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
  [Fintype X] [Fintype Y]

private def renumber (e : n ≃ m) (A : POVM m X) : POVM n X where
  effect x := (A.effect x).submatrix e e
  positive x := (A.positive x).submatrix e
  complete := by
    rw [← submatrix_one_equiv e, ← A.complete]
    ext i j
    simp only [Matrix.sum_apply, submatrix_apply]

omit [DecidableEq m] [DecidableEq n] in
private theorem trace_rename (e : n ≃ m) (R : Matrix m m ℂ) :
    (R.submatrix e e).trace = R.trace :=
  Fintype.sum_equiv e _ _ fun _ => rfl

private def renameState (e : n ≃ m) (ρ : State (m × m)) : State (n × n) where
  density := ρ.density.submatrix (e.prodCongr e) (e.prodCongr e)
  positive := ρ.positive.submatrix _
  trace_one := (trace_rename _ _).trans ρ.trace_one

theorem realize_born (G : LCS) (hm : 0 < Fintype.card m) (ρ : State (m × m))
    (A : ∀ r, POVM m (Answer G r)) (B : Fin G.vars → POVM m Bool) :
    ∃ S : Strategy G, ∀ r v a b,
      born S.state (S.alice r) (S.bob v) a b = born ρ (A r) (B v) a b := by
  let e := (Fintype.equivFin m).symm
  refine ⟨⟨_,_,hm,hm,renameState e ρ,fun r => renumber e (A r),fun v => renumber e (B v)⟩,
    fun r v a b => ?_⟩
  have hk : ((A r).effect a).submatrix e e ⊗ₖ ((B v).effect b).submatrix e e =
      ((A r).effect a ⊗ₖ (B v).effect b).submatrix (e.prodCongr e) (e.prodCongr e) := by
    ext ⟨i,j⟩ ⟨k,l⟩
    rfl
  simp only [born, renameState, renumber]
  rw [hk, submatrix_mul_equiv, trace_rename]

theorem realize (G : LCS) (hm : 0 < Fintype.card m) (ρ : State (m × m))
    (A : ∀ r, POVM m (Answer G r)) (B : Fin G.vars → POVM m Bool) :
    ∃ S : Strategy G, ∀ r i,
      win S.state (S.alice r) (S.bob (G.port r i)) (accepts (G:=G) r i) =
        win ρ (A r) (B (G.port r i)) (accepts (G:=G) r i) := by
  obtain ⟨S,hS⟩ := realize_born G hm ρ A B
  exact ⟨S,fun r i => by simp only [win,hS]⟩

end PZK.Projective
