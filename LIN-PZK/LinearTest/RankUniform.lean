import LinearTest.RankSequence

/-! # A finite list of group relations and a uniform positive tolerance

The list is chosen before the instance, tape, names, dimensions and ranks.
No computability or numerical estimate of this positive tolerance is claimed. -/
noncomputable section
namespace LinearTest.BitGame.ExternalPorts
open Filter Equiv Hamming Finset ChartsRecovery Character Parity
open scoped Topology Classical BigOperators
open Chart

variable {K O P : Type} [Fintype P] [Fintype O] [Fintype K]
    {r p : ℕ} [Fact p.Prime] {l : Filter ℕ}
    (n : ℕ) {δ c C : ℝ}
    (b : O → P → Test.W K) (off : (Fin r → ℤ) → Test.W K)
    {d : ℕ} (V : O → Shape r)
    (a : K → Block d r) (B : ∀ j, P → stabilizer d (V j).v)

omit [Fintype O] [Fintype K] in
theorem Family.geom_nn (D : Family K O r p) (hd : 0 < δ) (i : D.I) :
    0 ≤ D.geom n δ b i := by
  unfold Family.geom rankCost
  refine add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) (cutMean_nn ..)
  · exact expect_nonneg fun _ _ => by unfold repair; positivity
  · exact expect_nonneg fun _ _ => expect_nonneg fun _ _ => by unfold transport; positivity
  · exact div_nonneg (expect_nonneg fun _ _ =>
      expect_nonneg fun _ _ => path_nonneg ..) hd.le

theorem finite_recovery (hDim : 2 ≤ d) (ht : RelativeT.Property (Levi.SL d) ⊤)
    (ha : Subgroup.closure (Set.range a) = ⊤)
    (hb : ∀ j, Subgroup.closure (Set.range (B j)) = ⊤)
    (hw : ∀ j s, (Words.word (Atom.orient a) (b j s))⁻¹ = (B j s).val)
    (hoff : ∀ z, Words.word (Atom.orient a) (off z) = translation d z)
    (h2 : (2 : ZMod p) ≠ 0) (hd : 0 < δ) (hd' : δ ≤ 1) (hc : 0 ≤ C)
    (F : Finset (Fin r → ℤ)) (c : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ (W : Finset (Law a)) (η : ℝ), 0 < η ∧
      ∀ D : Family K O r p, D.Conditions n δ off c C F →
      D.loss ≤ η → weighted D.mass (D.geom n δ b) ≤ η →
      (∀ v ∈ W, weighted D.mass (fun j => relCost v (D.perm j)) ≤ η) →
        ∃ (M : ℕ) (_ : NeZero M) (f : Tape.Tables V D.tape M), joint V D.tape M f < ε := by
  by_contra! hbad
  obtain ⟨u,hu⟩ := exists_injective_nat (Law a)
  let W i := ((Set.finite_Iic i).preimage hu.injOn).toFinset
  let η (i : ℕ) : ℝ := 1 / ((i:ℝ)+1)
  have ht'' : Tendsto η atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose D h hl hg hr hfail using fun i => hbad (W i) (η i) (by unfold η; positivity)
  have hl' : Tendsto (fun i => (D i).loss) atTop (𝓝 0) :=
    squeeze_zero (fun i => expect_nonneg fun _ _ => Test.pointLoss_nn ..) hl ht''
  have hg' : Tendsto (fun i => weighted (D i).mass ((D i).geom n δ b)) atTop (𝓝 0) :=
    squeeze_zero (fun i => sum_nonneg fun j _ =>
      mul_nonneg ((h i).nn j) (Family.geom_nn n b _ hd j)) hg ht''
  have hr' (v : Law a) : Tendsto (fun i => weighted (D i).mass
      (fun j => relCost v ((D i).perm j))) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun i => sum_nonneg fun j _ =>
      mul_nonneg ((h i).nn j) (invariant.nonneg ..)) ?_ ht''
    filter_upwards [eventually_ge_atTop (u v)] with i hi
    exact hr i v (by simpa [W] using hi)
  obtain ⟨M,hM,f,hf⟩ := common_tables D n b off V a B hDim ht ha hb hw hoff
    le_rfl h2 hd hd' hc h hl' hg' hr'
  obtain ⟨i,hi⟩ := (hf.eventually_lt_const he).exists
  exact not_lt.mpr (hfail i (M i) (hM i) (f i)) hi

end LinearTest.BitGame.ExternalPorts
