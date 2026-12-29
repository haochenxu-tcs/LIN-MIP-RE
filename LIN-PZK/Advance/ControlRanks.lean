import Advance.ControlRecovery
import Advance.PathDirectRank

/-! A single selected positive-mass rank carries the finite chart
packet and the full native loss bound. No lower bound on that rank's
mass enters the selection. -/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 260000
namespace LinearTest.Hon.Generate.Center
open Test Words BitGame Draw ChartsRecovery Atom Equiv Filter Hamming Finset Character Parity
open BitGame.ExternalPorts
open scoped Classical Matrix Topology BigOperators

variable {r p : ℕ} {O : Type} [Fintype O] {l : Filter ℕ}
    {U : Type} [Fintype U] (V : O → Shape r)

def testCost (Y : Ground r → Perm U) : ℝ := ∑ w ∈ groundTests V, relCost w Y

theorem testCost_nn (Y : Ground r → Perm U) : 0 ≤ testCost V Y :=
  sum_nonneg fun _ _ => invariant.nonneg .. 

theorem testCost_le {w} (hw : w ∈ groundTests V) (Y : Ground r → Perm U) :
    relCost w Y ≤ testCost V Y :=
  single_le_sum (f:=fun t => relCost t Y) (fun _ _ => invariant.nonneg ..) hw

theorem testCost_sum {A : Type} [Fintype A] {X : A → Type} [∀ i, Fintype (X i)]
    (m : A → ℝ) (Y : ∀ i, Ground r → Perm (X i)) :
    weighted m (fun i => testCost V (Y i)) =
      ∑ w ∈ groundTests V, weighted m (fun i => relCost w (Y i)) := by
  simp only [weighted,testCost,mul_sum]
  rw [sum_comm]

variable [Fact p.Prime] (D : ℕ → ExternalPorts.Family (Ground r) O r p)
    (n : ℕ) {δ c C : ℝ} {F : Finset (Lattice r)}

def WeightedTests (l : Filter ℕ) : Prop :=
  ∀ w ∈ groundTests V, Tendsto (fun i =>
    weighted (D i).mass (fun j => relCost w ((D i).perm j))) l (𝓝 0)

theorem testCost_vanish (hr : WeightedTests V D l) :
    Tendsto (fun i => weighted (D i).mass (fun j => testCost V ((D i).perm j))) l (𝓝 0) := by
  simp only [testCost_sum]
  simpa only [sum_const_zero] using tendsto_finset_sum (groundTests V) hr

theorem finite_selection
    (h2 : (2 : ZMod p) ≠ 0) (hd : 0 < δ) (hd' : δ ≤ 1) (hc : 0 ≤ C)
    (h : ∀ i, (D i).Conditions n δ Draw.translate c C F)
    (hp : Tendsto (fun i => (D i).loss) l (𝓝 0))
    (hg : Tendsto (fun i => weighted (D i).mass
      ((D i).directCost n (fun o => guardWord (V o)))) l (𝓝 0))
    (hr : WeightedTests V D l) :
    ∃ j : ∀ i, (D i).I, (∀ i, 0 < (D i).mass (j i)) ∧
      FollowsTests (fun i => (D i).perm (j i)) V l ∧
      Tendsto (fun i => (D i).cost n (fun o => guardWord (V o)) Draw.translate (j i)) l (𝓝 0) := by
  let b := fun o => guardWord (V o)
  choose j hj he using fun i => (D i).direct_pick n b Draw.translate h2 hd hd' hc (h i)
    (fun j => testCost V ((D i).perm j)) (fun j => testCost_nn V _)
  have ht := testCost_vanish V D hr
  have hlim := (((((hp.const_mul c).const_mul C).add hg).add ht).const_mul ((2:ℝ)^n)).div_const δ
  simp only [mul_zero,add_zero,zero_div] at hlim
  have hnn (i) : 0 ≤ (D i).cost n b Draw.translate (j i) :=
    add_nonneg (rawLoss_nn ..) (cutMean_nn ..)
  have htj := squeeze_zero (fun i => testCost_nn V ((D i).perm (j i)))
    (fun i => (le_add_of_nonneg_left (hnn i)).trans (he i)) hlim
  refine ⟨j,hj,?_,squeeze_zero hnn
    (fun i => (le_add_of_nonneg_right (testCost_nn V _)).trans (he i)) hlim⟩
  exact fun _ hw => squeeze_zero (fun _ => invariant.nonneg ..)
    (fun _ => testCost_le V hw _) htj

theorem common_tables (hl : l ≤ atTop)
    (h2 : (2 : ZMod p) ≠ 0) (hd : 0 < δ) (hd' : δ ≤ 1) (hc : 0 ≤ C)
    (h : ∀ i, (D i).Conditions n δ Draw.translate c C F)
    (hp : Tendsto (fun i => (D i).loss) l (𝓝 0))
    (hg : Tendsto (fun i => weighted (D i).mass
      ((D i).directCost n (fun o => guardWord (V o)))) l (𝓝 0))
    (hr : WeightedTests V D l) :
    ∃ (M : ℕ → ℕ) (_ : ∀ i, NeZero (M i)) (f : ∀ i, Tape.Tables V (D i).tape (M i)),
      Tendsto (fun i => joint V (D i).tape (M i) (f i)) l (𝓝 0) := by
  obtain ⟨j,_,hy,hcost⟩ := finite_selection V D n h2 hd hd' hc h hp hg hr
  exact block_recovery (fun i => (D i).perm (j i)) V hy hl
    (fun i => (D i).tape) (fun i => (h i).bound) (fun i => (D i).bits n (j i)) hcost

end LinearTest.Hon.Generate.Center
