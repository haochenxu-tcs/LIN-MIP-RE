import BlockNames

/-!
# Lemma 9.3 for the reference model of binary linear games

The new game changes only the row tape and the row draw. The score
comparison is simultaneous for every finite-dimensional strategy with
arbitrary mixed state and POVMs. The support consists of distinct row
names, even for rows with identical equations.
-/

noncomputable section
namespace PZK.Resample

open LinearTest.Game PZK.Sampling PZK.Blocks Finset
open scoped BigOperators Classical

variable (G : LCS)

def prob (r : Support G) : ℝ := 𝔼 t, if base G t = r then (1 : ℝ) else 0

theorem prob_pos (r : Support G) : 0 < prob G r := by
  rw [prob, Fintype.expect_eq_sum_div_card]
  refine div_pos (Finset.sum_pos' ?_ ?_) (Nat.cast_pos.mpr Fintype.card_pos)
  · intro t _
    split <;> norm_num
  · obtain ⟨t,h⟩ := base_surj G r
    exact ⟨t, mem_univ _, by rw [if_pos h]; norm_num⟩

theorem average (f : Support G → ℝ) :
    (∑ r, prob G r * f r) = 𝔼 t, f (base G t) := by
  simp only [prob, Finset.expect_mul, ite_mul, one_mul, zero_mul]
  rw [← Finset.expect_sum_comm]
  simp

theorem normalized : (∑ r, prob G r) = 1 := by
  simpa only [mul_one, Fintype.expect_const] using average G (fun _ => 1)

def bits := Nat.clog 2 (Fintype.card (Support G)) + 1

private theorem sampler :
    ∃ draw : Tape (bits G) → Support G, Function.Surjective draw ∧
      ∀ f : Support G → ℝ, (∀ r, 0 ≤ f r) →
        (𝔼 t, f (base G t)) / 2 ≤ (𝔼 b, f (draw b)) ∧
        ((𝔼 t, f (base G t)) = 0 → (𝔼 b, f (draw b)) = 0) := by
  haveI : Nonempty (Support G) := ⟨base G (fun _ => false)⟩
  obtain ⟨d,hd,h⟩ := fair_row_sampler (prob G) (prob_pos G) (normalized G)
  exact ⟨d,hd,fun f hf => by rw [← average G f]; exact h f hf⟩

def game : LCS :=
  { G with tape := bits G, draw := fun b => ((sampler G).choose b).val }

theorem game_tape :
    (game G).tape = Nat.clog 2 (Fintype.card (Support G)) + 1 := rfl

theorem support_eq : Set.range (game G).draw = Set.range G.draw := by
  ext r
  constructor
  · rintro ⟨t,rfl⟩
    exact ((sampler G).choose t).property
  · intro hr
    obtain ⟨b,hb⟩ := (sampler G).choose_spec.1 ⟨r,hr⟩
    exact ⟨b,congrArg Subtype.val hb⟩

theorem support_card :
    Fintype.card (Support (game G)) = Fintype.card (Support G) :=
  Fintype.card_congr (Equiv.setCongr (support_eq G))

/-- Identical state and POVMs on both sides of the change of distribution. -/
def transport : Strategy G ≃ Strategy (game G) where
  toFun S := ⟨S.aliceDim, S.bobDim, S.alicePos, S.bobPos, S.state, S.alice, S.bob⟩
  invFun S := ⟨S.aliceDim, S.bobDim, S.alicePos, S.bobPos, S.state, S.alice, S.bob⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem row_unchanged (S : Strategy G) (r : Fin G.rows) :
    rowWin (transport G S) r = rowWin S r := rfl

theorem compare_scores (S : Strategy G) :
    (1 - score S) / 2 ≤ 1 - score (transport G S) ∧
    (score S = 1 → score (transport G S) = 1) := by
  let f (r : Support G) := 1 - rowWin S r.val
  have hf (r : Support G) : 0 ≤ f r := by
    haveI : NeZero (G.arity r.val) := ⟨(G.positive _).ne'⟩
    exact sub_nonneg.mpr (expect_le univ_nonempty fun _ _ => (win_bounds _ _ _ _).2)
  have h := (sampler G).choose_spec.2 f hf
  have old : (𝔼 t, f (base G t)) = 1 - score S := by
    unfold f
    rw [Finset.expect_sub_distrib, Fintype.expect_const]
    rfl
  have new : (𝔼 b, f ((sampler G).choose b)) = 1 - score (transport G S) := by
    unfold f
    rw [Finset.expect_sub_distrib, Fintype.expect_const]
    rfl
  rw [old, new] at h
  exact ⟨h.1, fun he => (sub_eq_zero.mp (h.2 (sub_eq_zero.mpr he.symm))).symm⟩

theorem perfect : attained G → attained (game G) := by
  rintro ⟨S, hs⟩
  exact ⟨transport G S, (compare_scores G S).2 hs⟩

/-- Supremal entangled value comparison. No attainment is needed here. -/
theorem sound : 1 - value G ≤ 2 * (1 - value (game G)) := by
  have hv : value (game G) ≤ 1 - (1 - value G) / 2 := by
    apply value_le.mpr
    intro T
    obtain ⟨S,rfl⟩ := (transport G).surjective T
    have h₁ := (compare_scores G S).1
    have h₂ := value_le.mp (le_refl (value G)) S
    linarith
  linarith

end PZK.Resample
