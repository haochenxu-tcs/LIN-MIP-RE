import SparseOpList

/-!
# Sparse multiplication correction (Lemma 6.5)

The finite estimate uses the original dimension for the two tested
defects, the enlarged dimension for the corrected errors, and the same
isometry and representation simultaneously for all address lists.
The limiting formulation allows any filter on the sequence index.
-/
noncomputable section
namespace PZK.SparseOp

open LinearTest LinearTest.Correction Finset Matrix Filter
open scoped Matrix BigOperators Topology
attribute [local instance] Matrix.frobeniusNormedAddCommGroup

variable {I : Type} [Fintype I]

/-- A constant depending only on the fixed generator set and its gap. -/
def listConstant (K : ℝ) (I : Type) [Fintype I] :=
  1344 * K * (2 + 2 * Fintype.card I * (384*K+4))

section Finite

variable {F n : Type} [Group F] [Fintype F] [Fintype n] [DecidableEq n] [Nonempty n]

/-- The sparse list test in (134), in normalized squared distance. -/
def test (U : F → unitaryGroup n ℂ) {N : ℕ} (h k : Fin N → F) :=
  𝔼 i, HS.dist₂ (U (h i*k i)) (U (h i) * U (k i)) ^ 2

omit [Nonempty n] in
theorem hs_sq_div (X Y : unitaryGroup n ℂ) :
    HS.dist₂ X Y ^ 2 = ‖X.val - Y.val‖ ^ 2 / Fintype.card n := by
  rw [HS.dist₂,div_pow,Real.sq_sqrt (Nat.cast_nonneg _)]

omit [Nonempty n] in
theorem sum_etaAt_eq (U : F → unitaryGroup n ℂ) (S : I → F) :
    (∑ i, etaAt U (S i)) = (∑ i, defect U (S i)) / Fintype.card n := by
  simp only [etaAt,defect,sum_div]

omit [Fintype F] [Nonempty n] in
theorem list_test_eq (U : F → unitaryGroup n ℂ) {N : ℕ} (h k : Fin N → F) :
    test U h k = (𝔼 i, ‖(U (h i*k i)).val - (U (h i)).val * (U (k i)).val‖^2) /
      Fintype.card n := by
  simp only [test,hs_sq_div,div_eq_mul_inv,← expect_mul]
  rfl

/-- Quantitative correction with no assumption on the distribution of
addresses. Even a constant address list is allowed. -/
theorem correct (U : F → unitaryGroup n ℂ) (S : I → F)
    {K : ℝ} (k0 : 0 ≤ K) (gap : Gap S K) :
    ∃ (d : Type) (_ : Fintype d) (_ : DecidableEq d) (ρ : F →* unitaryGroup d ℂ)
      (T : Matrix d n ℂ) (hT : Tᴴ * T = 1),
      Fintype.card n ≤ Fintype.card d ∧
      (Fintype.card d : ℝ) / Fintype.card n ≤ 1 + 16 * K * ∑ i, etaAt U (S i) ∧
      (∀ i, HS.dist₂ (ρ (S i)) (pad T hT (U (S i))) ^ 2 ≤
        (384 * K + 4) * ∑ j, etaAt U (S j)) ∧
      ∀ (N : ℕ) (h k : Fin N → F), Function.Injective k →
        Function.Injective (fun i => h i * k i) → Fintype.card F = 168*N →
        (𝔼 i, HS.dist₂ (ρ (h i)) (pad T hT (U (h i))) ^ 2) ≤
          listConstant K I * (∑ j, etaAt U (S j)) + 2 * test U h k := by
  obtain ⟨d,fd,dd,ρ,T,hT,hl,hu,he⟩ := correct_generators U S k0 gap
  have hn : (0:ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
  haveI hd : Nonempty d := Fintype.card_pos_iff.mp (Fintype.card_pos.trans_le hl)
  refine ⟨d,fd,dd,ρ,T,hT,hl,?_,?_,?_⟩
  · rw [sum_etaAt_eq,← mul_div_assoc,← sub_le_iff_le_add',← div_self hn.ne',← sub_div]
    exact div_le_div_of_nonneg_right hu hn.le
  · intro i
    rw [hs_sq_div,sum_etaAt_eq,← mul_div_assoc]
    exact (div_le_div_of_nonneg_left (sq_nonneg _) hn (Nat.cast_le.mpr hl)).trans
      (div_le_div_of_nonneg_right (he i) hn.le)
  · intro N h k hk hp hc
    have H := list_bound U S k0 gap ρ T hT he h k hk hp hc
    simp only [hs_sq_div,sum_etaAt_eq,list_test_eq,div_eq_mul_inv,← expect_mul]
    simp only [← div_eq_mul_inv,← mul_div_assoc,← add_div]
    refine (div_le_div_of_nonneg_left (expect_nonneg fun _ _ => sq_nonneg _) hn
      (Nat.cast_le.mpr hl)).trans (div_le_div_of_nonneg_right ?_ hn.le)
    refine H.trans_eq ?_
    unfold listConstant
    ring

end Finite

section Sequence
variable {Γ : Type} [Group Γ] {F n : ℕ → Type} [∀ j, Group (F j)] [∀ j, Fintype (F j)]
  [∀ j, Fintype (n j)] [∀ j, DecidableEq (n j)] [∀ j, Nonempty (n j)] {l : Filter ℕ}

/-- Lemma 6.5. The representation and isometry are chosen *before*
quantifying over all address lists, possibly with repeated entries. The
generator conclusion holds even for a varying choice of generator. The
input map need not take the identity to the identity. -/
theorem lemma_6_5 (S : I → Γ) (hg : Subgroup.closure (Set.range S) = ⊤)
    (ht : RelativeT.Property Γ ⊤)
    (q : ∀ j, Γ →* F j) (hq : ∀ j, Function.Surjective (q j))
    (U : ∀ j, F j → unitaryGroup (n j) ℂ)
    (ha : ∀ i, Tendsto (fun j => etaAt (U j) (q j (S i))) l (𝓝 0)) :
    ∃ (d : ℕ → Type) (_ : ∀ j, Fintype (d j)) (_ : ∀ j, DecidableEq (d j))
      (ρ : ∀ j, F j →* unitaryGroup (d j) ℂ)
      (T : ∀ j, Matrix (d j) (n j) ℂ) (hT : ∀ j, (T j)ᴴ * T j = 1),
      (∀ j, Fintype.card (n j) ≤ Fintype.card (d j)) ∧
      Tendsto (fun j => (Fintype.card (d j) : ℝ) / Fintype.card (n j)) l (𝓝 1) ∧
      (∀ a : ℕ → I, Tendsto (fun j => HS.dist₂ (ρ j (q j (S (a j))))
          (pad (T j) (hT j) (U j (q j (S (a j)))))) l (𝓝 0)) ∧
      ∀ (N : ℕ → ℕ) (h k : ∀ j, Fin (N j) → F j), (∀ j, Function.Injective (k j)) →
        (∀ j, Function.Injective (fun i => h j i * k j i)) →
        (∀ j, Fintype.card (F j) = 168 * N j) →
        Tendsto (fun j => test (U j) (h j) (k j)) l (𝓝 0) →
        Tendsto (fun j => 𝔼 i, HS.dist₂ (ρ j (h j i))
          (pad (T j) (hT j) (U j (h j i))) ^ 2) l (𝓝 0) := by
  obtain ⟨K,hK,gap⟩ := gap_of_property S hg ht
  choose d fd dd ρ T hT hl hu he hb using fun j =>
    correct (U j) (q j ∘ S) hK.le (gap.push (q j) (hq j))
  have H : Tendsto (fun j => ∑ i, etaAt (U j) (q j (S i))) l (𝓝 0) := by
    simpa only [sum_const_zero] using tendsto_finset_sum univ (fun i _ => ha i)
  refine ⟨d,fd,dd,ρ,T,hT,hl,?_,?_,?_⟩
  · have lower (j) : (1:ℝ) ≤ (Fintype.card (d j) : ℝ) / Fintype.card (n j) :=
      (one_le_div (by positivity)).mpr (Nat.cast_le.mpr (hl j))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ lower hu
    simpa only [Function.comp_apply,mul_zero,add_zero] using ((H.const_mul (16*K)).const_add 1)
  · intro a
    have H' : Tendsto (fun j => HS.dist₂ (ρ j (q j (S (a j))))
        (pad (T j) (hT j) (U j (q j (S (a j))))) ^ 2) l (𝓝 0) := by
      refine squeeze_zero (fun _ => sq_nonneg _) (fun j => he j (a j)) ?_
      simpa only [Function.comp_apply,mul_zero] using H.const_mul (384*K+4)
    simpa only [Real.sqrt_sq (HS.invariant.nonneg _ _),Real.sqrt_zero] using H'.sqrt
  · intro N h k hk hp hc hw
    refine squeeze_zero (fun _ => expect_nonneg fun _ _ => sq_nonneg _)
      (fun j => hb j (N j) (h j) (k j) (hk j) (hp j) (hc j)) ?_
    simpa only [Function.comp_apply,mul_zero,zero_add] using
      (H.const_mul (listConstant K I)).add (hw.const_mul 2)

end Sequence
end PZK.SparseOp
