import Recovery.MassTransfer

/-!
# Correction of a scalar word pulled back from the expanding component

Only the affine tests on the original, unrepaired generators are
assumed. The chosen triangle system, symmetry and code are independent
of the word. The relative error on retained flags uses the original
word at the base point of that flag.
-/
noncomputable section
namespace LinearTest.PanelRepair.Template
open Atlas Repair Repair.Flags Pruning Filter ExpanderMass
open scoped Classical Topology

attribute [local instance] Atlas.sourceF Atlas.sourceV Atlas.sourceE Atlas.sourceEdges

variable {p m : ℕ} [Fact p.Prime] {δ η : ℝ}
    {Q : Type} [Fintype Q] [Nonempty Q] (D : Template p Q)
    {L Y : ℕ → Type} [∀ n, Group (L n)] [∀ n, Fintype (L n)]
    [∀ n, Fintype (Y n)] [∀ n, Nonempty (Y n)] [∀ n, MulAction (L n) (Y n × Q)]
    (U : ∀ i n, D.J i → Equiv.Perm (Y n)) {I : Type} [Fintype I]

theorem scalar_lift (hp : Sufficient m p δ η)
    (hd : ∀ i, p ≤ Fintype.card (D.U i) ∧ Fintype.card (D.U i) ≤ p^m)
    (A : ∀ n, Free (L n) (Y n))
    (hb : ∀ n (a : L n) (x : Y n × Q), a • x = ((A n).act a x.1,x.2))
    (hc : ∀ i n a h x, U i n h ((A n).act a x) = (A n).act a (U i n h x))
    (ht : ∀ i h k, Tendsto (fun n => density
      {x | U i n h (U i n k x) ≠ U i n (h*k) x}) atTop (𝓝 0))
    (hm : D.Common U)
    (σ : ∀ n, I → Equiv.Perm (Y n))
    {h : ℝ} (hh : 0 < h) (hexp : ∀ n, Expands (σ n) h)
    (τ : ∀ n, I → Y n → Equiv.Perm Q) (w : I → List D.Letter)
    (hw : ∀ i, Tendsto (fun n => density
      {x : Y n × Q | PanelEdits.evaluate (D.read U) (w i) n x ≠ (σ n i x.1, τ n i x.1 x.2)})
      atTop (𝓝 0)) :
    let q := Fintype.card Q
    ∃ P : ∀ n, Atlas p (L n) (Y n × Q), D.Tracks U P ∧ D.Reads U P ∧
      ∃ C : ∀ n, Cover (P n).source (p^m * (p * p^m)) δ η,
        (∀ n, (C n).Realizes q) ∧ (∀ n, (C n).Acts q (L n)) ∧
        Tendsto (fun n => (C n).density q) atTop (𝓝 1) ∧
        0 < lower (1/Real.sqrt p) η / (2*(q:ℝ)) ∧
        (∀ n f, f ∈ (C n).code q → f ≠ 0 →
          lower (1/Real.sqrt p) η / (2*(q:ℝ)) ≤ (C n).relativeWeight q f) ∧
        ∀ f : ∀ n, Y n → ZMod p, D.GoodInput U f →
          ∃ g : ∀ n, (C n).Word q, (∀ n, g n ∈ (C n).code q) ∧
            Tendsto (fun n => (C n).relativeError q ((P n).lift (f n ∘ Prod.fst)) (g n))
              atTop (𝓝 0) := by
  intro q
  obtain ⟨P,hP,hr⟩ := D.realize_reads U A hb hc ht hm
  choose R hR he using hP.moves
  have hs (n : ℕ) (i : Fin 3) :
      p ≤ Fintype.card ((P n).j i).U ∧ Fintype.card ((P n).j i).U ≤ p^m := by
    rw [hP.size]
    exact hd i
  obtain ⟨C,hc',ha',hd',_,hp',hw',hfix⟩ := Atlas.expander P hp hs hP.reversal hP.glue Sigma.fst
    (fun n k => R k n) (fun n k => hR k n) (D.read U) he σ hh hexp τ w hw
  refine ⟨P,hP,hr,C,hc',ha',hd',hp',hw',?_⟩
  intro f hf
  have rates := Atlas.lift_rates P (fun n => f n ∘ Prod.fst) hP.glue (D.track_rates U P hr f hf)
  exact hfix _ rates.1 rates.2

end LinearTest.PanelRepair.Template
