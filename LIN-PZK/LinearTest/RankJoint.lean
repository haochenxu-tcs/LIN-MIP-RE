import LinearTest.RankData

/-! # A common rank for predicate, invariance and arbitrary additional costs -/
noncomputable section
namespace LinearTest.BitGame.ExternalPorts
open Filter Equiv Hamming Finset ChartsRecovery Character Parity
open scoped Topology Classical BigOperators
namespace Family

variable {K O P : Type} [Fintype P] {r p : ℕ} [Fact p.Prime]
    (D : Family K O r p) (n : ℕ) {δ c C : ℝ} (b : O → P → Test.W K)
    (off : (Fin r → ℤ) → Test.W K) {F : Finset (Fin r → ℤ)}

theorem pick (h2 : (2 : ZMod p) ≠ 0) (hd : 0 < δ) (hd' : δ ≤ 1) (hc : 0 ≤ C)
    (h : D.Conditions n δ off c C F) (t : D.I → ℝ) (hnt : ∀ i, 0 ≤ t i) :
    ∃ i, 0 < D.mass i ∧ D.cost n b off i + t i ≤
      (2^n * (C * (c * D.loss) + weighted D.mass (D.geom n δ b) + weighted D.mass t)) / δ := by
  let x i := cutMean D.tape b (ChartsRecovery.read (D.perm i)) (D.bits n i)
  let y i := x i + t i
  obtain ⟨i,hi,_,he⟩ := ranked n D.mass D.patch D.perm D.lab D.point D.field D.mask
    D.access D.tests h.nn h.prob h.exp2 h2 hd hd' hc h.cov h.size h.rel h.inv h.dist
    h.code h.signal (fun ω => (h.bound ω).1) h.dom D.links y
  refine ⟨i,hi,?_⟩
  have hg : (∑ j, D.mass j * rankCost D.patch D.perm D.lab D.point D.field
      D.access δ D.links y j) = weighted D.mass (D.geom n δ b) + weighted D.mass t := by
    simp only [weighted,← sum_add_distrib,← mul_add,geom,rankCost,y,x,add_assoc]
  rw [hg,← add_assoc] at he
  rw [le_div_iff₀ hd,mul_comm]
  unfold cost nativeLoss
  rw [raw D n off h.internal,add_assoc,mul_add]
  have hn : 0 ≤ y i := add_nonneg (cutMean_nn ..) (hnt i)
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (hd'.trans (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))) hn)).trans he

end Family
end LinearTest.BitGame.ExternalPorts
