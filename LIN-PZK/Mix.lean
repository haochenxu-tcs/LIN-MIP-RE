import LinearTest.Game
import Mathlib.Data.Matrix.Block

/-!
## A shared classical register inside a finite tensor strategy

The diagonal blocks of the state are ρ/|I| at (i,i), zero at (i,j) for i ≠ j.
Each player uses only its own flag to choose a local permutation of outcomes.
The Born law below holds for every pair of questions, including non-incidences.
-/
noncomputable section
namespace PZK.Mix
open LinearTest.Game Matrix Finset
open scoped Matrix ComplexOrder Kronecker BigOperators
variable {D E I A B X Y : Type} [Fintype D] [Fintype E] [Fintype I]
  [DecidableEq D] [DecidableEq E] [DecidableEq I]
  [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [Fintype X] [Fintype Y]

omit [DecidableEq D] in
private theorem block_psd (M : I → Matrix D D ℂ) (hm : ∀ i, (M i).PosSemidef) :
    (blockDiagonal M).PosSemidef := by
  choose F hf using fun i => posSemidef_iff_eq_transpose_mul_self.mp (hm i)
  apply posSemidef_iff_eq_transpose_mul_self.mpr
  refine ⟨blockDiagonal F, ?_⟩
  rw [blockDiagonal_conjTranspose, ← blockDiagonal_mul]
  exact congrArg blockDiagonal (funext hf)

omit [DecidableEq D] in
private theorem scale_psd (M : Matrix D D ℂ) (hM : M.PosSemidef) (r : ℝ) (hr : 0 ≤ r) :
    (r • M).PosSemidef := by
  obtain ⟨F,hf⟩ := posSemidef_iff_eq_transpose_mul_self.mp hM
  refine posSemidef_iff_eq_transpose_mul_self.mpr ⟨Real.sqrt r • F, ?_⟩
  rw [conjTranspose_smul, star_trivial, smul_mul_assoc, mul_smul_comm, smul_smul,
    Real.mul_self_sqrt hr, hf]

omit [DecidableEq A] [DecidableEq D] in
private theorem tr_equiv (e : A ≃ D) (M : Matrix D D ℂ) :
    (M.submatrix e e).trace = M.trace :=
  Fintype.sum_equiv e _ _ fun _ => rfl

def measurement (e : A ≃ D × I) (P : POVM D X) (f : I → Equiv.Perm X) : POVM A X where
  effect x := (blockDiagonal fun i => P.effect (f i x)).submatrix e e
  positive x := (block_psd _ (fun i => P.positive (f i x))).submatrix e
  complete := by
    have h : ∑ x, blockDiagonal (fun i => P.effect (f i x)) = 1 := by
      change ∑ x, (blockDiagonalAddMonoidHom D D I ℂ) (fun i => P.effect (f i x)) = 1
      rw [← map_sum]
      have he : ∑ x, (fun i => P.effect (f i x)) = (1 : I → Matrix D D ℂ) := by
        funext i
        rw [Finset.sum_apply, Equiv.sum_comp (f i) P.effect, P.complete]
        rfl
      rw [he]
      exact blockDiagonal_one
    ext a b
    rw [← submatrix_one_equiv e, ← h]
    simp only [Matrix.sum_apply, submatrix_apply]

def shuffle (e : A ≃ D × I) (d : B ≃ E × I) : A × B ≃ (D × E) × (I × I) :=
  (e.prodCongr d).trans (Equiv.prodProdProdComm D I E I)

def flags (ρ : State (D × E)) (ij : I × I) : Matrix (D × E) (D × E) ℂ :=
  if ij.1 = ij.2 then (Fintype.card I : ℝ)⁻¹ • ρ.density else 0

variable [Nonempty I]

def shared (e : A ≃ D × I) (d : B ≃ E × I) (ρ : State (D × E)) : State (A × B) where
  density := (blockDiagonal (flags (I := I) ρ)).submatrix (shuffle e d) (shuffle e d)
  positive := by
    apply PosSemidef.submatrix
    apply block_psd
    intro ij
    unfold flags
    split
    · exact scale_psd _ ρ.positive _ (by positivity)
    · exact PosSemidef.zero
  trace_one := by
    rw [tr_equiv, trace_blockDiagonal, Fintype.sum_prod_type]
    have hc : (Fintype.card I : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp [flags,ite_apply,apply_ite Matrix.trace, trace_smul, ρ.trace_one,
      Complex.real_smul, nsmul_eq_mul, hc]

omit [Nonempty I] [Fintype D] [Fintype E] [Fintype I] [DecidableEq D] [DecidableEq E]
  [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
private theorem tensor_blocks (e : A ≃ D × I) (d : B ≃ E × I)
    (P : I → Matrix D D ℂ) (Q : I → Matrix E E ℂ) :
    (blockDiagonal P).submatrix e e ⊗ₖ (blockDiagonal Q).submatrix d d =
    (blockDiagonal fun ij : I × I => P ij.1 ⊗ₖ Q ij.2).submatrix
      (shuffle e d) (shuffle e d) := by
  ext ⟨a,b⟩ ⟨a',b'⟩
  simp only [kronecker_apply, submatrix_apply, blockDiagonal_apply, shuffle,
    Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.prodProdProdComm_apply, Prod.mk.injEq]
  by_cases h : (e a).2 = (e a').2 <;> by_cases k : (d b).2 = (d b').2 <;> simp [h,k]

theorem born_shared (e : A ≃ D × I) (d : B ≃ E × I)
    (ρ : State (D × E)) (P : POVM D X) (Q : POVM E Y)
    (f : I → Equiv.Perm X) (g : I → Equiv.Perm Y) (x : X) (y : Y) :
    born (shared e d ρ) (measurement e P f) (measurement d Q g) x y =
      𝔼 i, born ρ P Q (f i x) (g i y) := by
  simp only [born, shared, measurement]
  rw [tensor_blocks, submatrix_mul_equiv, tr_equiv, ← blockDiagonal_mul, trace_blockDiagonal,
      Fintype.sum_prod_type, Fintype.expect_eq_sum_div_card]
  simp only [flags, ite_mul, zero_mul, apply_ite Matrix.trace, trace_zero, smul_mul_assoc,
    trace_smul, Finset.sum_ite_eq, mem_univ, if_true, Complex.re_sum, Complex.real_smul,
    Complex.re_ofReal_mul, ← Finset.mul_sum, div_eq_inv_mul]

/-- The same new strategy implements all of the specified conditional laws. The
permutations map the new output to its unpermuted preimage. -/
theorem realize {G : LCS} (S : Strategy G)
    (f : ∀ r, I → Equiv.Perm (Answer G r)) (g : Fin G.vars → I → Equiv.Perm Bool) :
    ∃ T : Strategy G, ∀ r v a b,
      born T.state (T.alice r) (T.bob v) a b =
        𝔼 i, born S.state (S.alice r) (S.bob v) (f r i a) (g v i b) := by
  let e := (Fintype.equivFin (Fin S.aliceDim × I)).symm
  let d := (Fintype.equivFin (Fin S.bobDim × I)).symm
  haveI : NeZero S.aliceDim := ⟨S.alicePos.ne'⟩
  haveI : NeZero S.bobDim := ⟨S.bobPos.ne'⟩
  exact ⟨⟨_,_,Fintype.card_pos,Fintype.card_pos,shared e d S.state,
    fun r => measurement e (S.alice r) (f r),fun v => measurement d (S.bob v) (g v)⟩,
    fun r v a b => born_shared e d _ _ _ _ _ a b⟩

end PZK.Mix
