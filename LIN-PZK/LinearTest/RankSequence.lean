import LinearTest.RankJoint

/-! # From weighted point, link, and code errors to one common period per instance

There is no lower bound on a single rank's weight. Even the fixed relation
errors need only go to zero after averaging over the ranks. -/
noncomputable section
namespace LinearTest.BitGame.ExternalPorts
open Filter Equiv Hamming Finset ChartsRecovery Character Parity
open scoped Topology Classical BigOperators
open Chart

variable {K O P : Type} [Fintype P] [Fintype O] [Fintype K]
    {r p : ℕ} [Fact p.Prime] {l : Filter ℕ}
    (D : ℕ → Family K O r p) (n : ℕ) {δ c C : ℝ}
    (b : O → P → Test.W K) (off : (Fin r → ℤ) → Test.W K)
    {F : Finset (Fin r → ℤ)} {d : ℕ} (V : O → Shape r)
    (a : K → Block d r) (B : ∀ j, P → stabilizer d (V j).v)

omit [Fintype O] in
theorem simultaneous (hl : l ≤ atTop)
    (h2 : (2 : ZMod p) ≠ 0) (hd : 0 < δ) (hd' : δ ≤ 1) (hc : 0 ≤ C)
    (h : ∀ i, (D i).Conditions n δ off c C F)
    (hp : Tendsto (fun i => (D i).loss) l (𝓝 0))
    (hg : Tendsto (fun i => weighted (D i).mass ((D i).geom n δ b)) l (𝓝 0))
    (hr : ∀ v : Law a, Tendsto (fun i => weighted (D i).mass
      (fun j => relCost v ((D i).perm j))) l (𝓝 0)) :
    ∃ j : ∀ i, (D i).I, (∀ i, 0 < (D i).mass (j i)) ∧
      Laws a (fun i => (D i).perm (j i)) l ∧
      Tendsto (fun i => (D i).cost n b off (j i)) l (𝓝 0) := by
  obtain ⟨t,hn,ht,hrel⟩ := control_laws (fun i => (D i).mass) a (fun i => (D i).perm)
    hl (fun i => (h i).nn) hr
  choose j hj hj' using fun i => (D i).pick n b off h2 hd hd' hc (h i) (t i) (hn i)
  have hlim := (((((hp.const_mul c).const_mul C).add hg).add ht).const_mul ((2:ℝ)^n)).div_const δ
  simp only [mul_zero,add_zero,zero_div] at hlim
  have hn' i : 0 ≤ (D i).cost n b off (j i) :=
    add_nonneg (rawLoss_nn ..) (cutMean_nn ..)
  have h₁ := squeeze_zero (fun i => hn i (j i))
    (fun i => (le_add_of_nonneg_left (hn' i)).trans (hj' i)) hlim
  exact ⟨j,hj,hrel j h₁,squeeze_zero hn'
    (fun i => (le_add_of_nonneg_right (hn i (j i))).trans (hj' i)) hlim⟩

theorem common_tables (hDim : 2 ≤ d) (ht : RelativeT.Property (Levi.SL d) ⊤)
    (ha : Subgroup.closure (Set.range a) = ⊤)
    (hb : ∀ j, Subgroup.closure (Set.range (B j)) = ⊤)
    (hw : ∀ j s, (Words.word (Atom.orient a) (b j s))⁻¹ = (B j s).val)
    (hoff : ∀ z, Words.word (Atom.orient a) (off z) = translation d z)
    (hl : l ≤ atTop)
    (h2 : (2 : ZMod p) ≠ 0) (hd : 0 < δ) (hd' : δ ≤ 1) (hc : 0 ≤ C)
    (h : ∀ i, (D i).Conditions n δ off c C F)
    (hp : Tendsto (fun i => (D i).loss) l (𝓝 0))
    (hg : Tendsto (fun i => weighted (D i).mass ((D i).geom n δ b)) l (𝓝 0))
    (hr : ∀ v : Law a, Tendsto (fun i => weighted (D i).mass
      (fun j => relCost v ((D i).perm j))) l (𝓝 0)) :
    ∃ (M : ℕ → ℕ) (_ : ∀ i, NeZero (M i)) (f : ∀ i, Tape.Tables V (D i).tape (M i)),
      Tendsto (fun i => joint V (D i).tape (M i) (f i)) l (𝓝 0) := by
  obtain ⟨j,_,hy,hcost⟩ := simultaneous D n b off a hl h2 hd hd' hc h hp hg hr
  exact block_recovery (fun i => (D i).perm (j i)) V b off a B hDim ht ha hb hw hoff hy hl
    (fun i => (D i).tape) (fun i => (h i).bound) (fun i => (D i).bits n (j i)) hcost

end LinearTest.BitGame.ExternalPorts
