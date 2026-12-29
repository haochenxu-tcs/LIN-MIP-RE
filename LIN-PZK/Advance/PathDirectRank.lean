import LinearTest.DrawCommon

/-! # Direct rank selection with observed profile discrepancies

Each query pays a single mismatch indicator. This permits different
witnesses for the same two patches at different paths, avoiding any
need for simultaneous path-independent maps between the patches. -/
noncomputable section
set_option maxHeartbeats 280000
namespace LinearTest.BitGame.ExternalPorts.Family
open Filter Equiv Hamming Finset ChartsRecovery Character Parity
open scoped Topology Classical BigOperators

variable {K O P : Type} [Fintype P] {r p : ℕ} [Fact p.Prime]
    (D : Family K O r p) (n : ℕ) {δ c C : ℝ} (b : O → P → Test.W K)
    (off : (Fin r → ℤ) → Test.W K) {F : Finset (Fin r → ℤ)}

def mismatchMean (i : D.I) :=
  𝔼 a, discrepancy n (D.patch i) (D.perm i) (chart (D.access a))

def directCost (i : D.I) :=
  repairMean (D.patch i) D.field +
    (𝔼 a, displacement (D.patch i) (D.perm i) (D.lab i) D.point (D.access a)) +
    D.mismatchMean n i + cutMean D.tape b (ChartsRecovery.read (D.perm i)) (D.bits n i)

theorem mismatch_nn (i : D.I) : 0 ≤ D.mismatchMean n i := by
  refine expect_nonneg fun _ _ => expect_nonneg fun _ _ => ?_
  unfold mismatch
  split <;> norm_num

private theorem direct_arith {δ pow reject point repair access discrepancy cut extra : ℝ}
    (hj : δ*reject ≤ pow*(point + (repair+access)) + discrepancy)
    (hm : discrepancy ≤ pow*discrepancy)
    (hu : δ*(cut+extra) ≤ pow*(cut+extra)) :
    δ*(reject+cut+extra) ≤ pow*(point+(repair+access+discrepancy+cut+extra)) := by
  linarith only [hj,hm,hu]

theorem direct_local (h2 : (2 : ZMod p) ≠ 0) (hd : δ ≤ 1)
    (h : D.Conditions n δ off c C F) (t : D.I → ℝ) (hnt : ∀ i, 0 ≤ t i) (i : D.I) :
    δ * (D.cost n b off i + t i) ≤
      2^n * (rankWeight D.patch D.point D.field (fun a => (D.access a).native) i +
        (D.directCost n b i + t i)) := by
  have hj := joint_local n (D.patch i) (D.perm i) (D.lab i) D.point D.field (h.exp2 i) h2 hd
    (h.size i) (h.rel i) (h.inv i) (h.dist i) (h.code i) (h.signal i)
    D.access (fun ω => (h.bound ω).1)
  have ht : 0 ≤ cutMean D.tape b (ChartsRecovery.read (D.perm i)) (D.bits n i) + t i :=
    add_nonneg (cutMean_nn ..) (hnt i)
  have hp : 1 ≤ (2:ℝ)^n := one_le_pow₀ (by norm_num)
  have hu := mul_le_mul_of_nonneg_right (hd.trans hp) ht
  have hm := le_mul_of_one_le_left (D.mismatch_nn n i) hp
  unfold cost nativeLoss
  rw [raw D n off h.internal]
  exact direct_arith hj hm hu

theorem direct_pick (h2 : (2 : ZMod p) ≠ 0) (hd : 0 < δ) (hd' : δ ≤ 1) (hc : 0 ≤ C)
    (h : D.Conditions n δ off c C F) (t : D.I → ℝ) (hnt : ∀ i, 0 ≤ t i) :
    ∃ i, 0 < D.mass i ∧ D.cost n b off i + t i ≤
      (2^n * (C * (c * D.loss) + weighted D.mass (D.directCost n b) + weighted D.mass t)) / δ := by
  obtain ⟨i,hi,he⟩ := select_rank D.mass D.patch D.point D.field D.mask
    (fun a => (D.access a).native) D.tests h.cov h.nn h.prob hc h.dom
    (fun j => D.directCost n b j + t j)
  refine ⟨i,hi,?_⟩
  rw [le_div_iff₀ hd,mul_comm]
  refine (D.direct_local n b off h2 hd' h t hnt i).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [mul_add,sum_add_distrib] at he
  rw [add_assoc]
  exact he

end LinearTest.BitGame.ExternalPorts.Family
