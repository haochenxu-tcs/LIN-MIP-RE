import Recovery.HonRelations

/-! The branch matching the reserved native names with the fixed external
generators is present in the full sampler. Its point loss carries a
constant bound independent of the size of the period. -/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 450000
namespace LinearTest.Draw
open Test Words Filter Atom Finset Parity
open scoped Classical BigOperators Topology

theorem anchor_test {I : Type} {m t : ℕ} (hm : 0 < m) (name : Gamma → I)
    (v : Bits t → Test (Label I m)) (f : Test (Label I m) → ℝ)
    (hf : ∀ x, 0 ≤ f x) (a : AnchorSet) :
    f (.raw (anchorWord (.inl (name a.val)) (.inr (reduction m a.val)))) ≤
      512 * (𝔼 z, f (anchored name v z)) := by
  have h := (adjoin_coverage Sum.inr (fun g => .inl (name g)) v hm 0 le_rfl).anchor
    a.val a.property (fun w => f (.raw w)) (fun _ => hf _)
  rw [add_zero] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  unfold rawMean
  apply expect_le_expect
  intro z _
  change rawValue _ (anchored name v z) ≤ _
  cases anchored name v z
  · exact le_rfl
  · exact hf _
  · exact hf _

namespace Plan.Presentation
variable {r k p L : ℕ} [Fact p.Prime] {O : Type} {P : ℕ → Plan r k O}
    (D : Presentation P L) {l : Filter ℕ} {R : MatrixData P p}
    {S : ∀ i, (P i).Points p} {d : ℕ → ℝ}
    (hs : D.Readout R l S d)

include hs in
theorem anchor_limit (a : AnchorSet)
    (hu : ∀ i, D.u i (anchorWord (.inl (D.name i a.val))
      (.inr (reduction (P i).m a.val))) = true) :
    Tendsto (fun i => Hamming.d ((S i).native (D.name i a.val))
      ((S i).external (reduction (P i).m a.val))) l (𝓝 0) := by
  have hv := hs.allLoss.const_mul 512
  rw [mul_zero] at hv
  refine squeeze_zero (fun i => Hamming.invariant.nonneg _ _) (fun i => ?_) hv
  have h := anchor_test (P i).pos (D.name i) ((P i).remaining (D.v i))
    (pointLoss (D.u i) (S i).read (S i).f) (pointLoss_nn _ _ _) a
  rw [pointLoss,hu,if_pos rfl,Roster.ham_d] at h
  simp only [anchorWord,word,orient,if_true,Bool.false_eq_true,if_false,mul_one,
    Hon.System.hamming_cancel] at h
  exact h

end Plan.Presentation

theorem disagreement_d {A : Type} [Fintype A] [DecidableEq A] {r : A → ℕ}
    (u v : Equiv.Perm (Pt r)) : disagreement u v = Hamming.d u v := by
  rw [disagreement_ham,Plan.Roster.ham_d,← Hamming.invariant.left v,
      mul_inv_cancel_left,mul_one]

end LinearTest.Draw
