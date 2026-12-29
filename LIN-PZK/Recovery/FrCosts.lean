import Recovery.FrTowerGap
import Recovery.FrSequence

/-! The geometry may be established on a common Cartesian power.
This file transfers loss and removes the ambient commutator cost. -/
noncomputable section
namespace LinearTest.Framing
open Draw Draw.Plan Draw.Plan.Presentation ChartsRecovery Filter Finset
open scoped Classical Topology BigOperators
variable {r k p L : ℕ} {O : Type} [Fact p.Prime] {l : Filter ℕ}

structure Remaining (P : ℕ → Plan r k O) (V : O → Shape r)
    (S : ∀ i, (P i).Points p) (G : ∀ i, Geometry (S i)) (a : ∀ i, Connection (G i))
    (δ C : ℝ) (l : Filter ℕ) : Prop where
  valid : ∀ i, (G i).Valid δ C
  repair : Tendsto (fun i => (G i).repairError) l (𝓝 0)
  access : Tendsto (fun i => accessBudget (G i) (a i)) l (𝓝 0)
  path : Tendsto (fun i => pathBudget (G i) (a i)) l (𝓝 0)
  localGuards : Tendsto (fun i => Framing.guards (G i) (a i) V δ - ambient (G i) V) l (𝓝 0)
  laws : ∀ w, Tendsto (fun i => lawBudget (G i) (a i) w) l (𝓝 0)

theorem remove_term {P : ℕ → Plan r k O} {V : O → Shape r}
    {S : ∀ i, (P i).Points p} {G : ∀ i, Geometry (S i)} {a : ∀ i, Connection (G i)}
    {δ C : ℝ} (hv : Remaining P V S G a δ C l)
    (h : Tendsto (fun i => ambient (G i) V) l (𝓝 0)) :
    Budgets P V S G a δ C l := by
  refine ⟨hv.valid,hv.repair,hv.access,hv.path,?_,hv.laws⟩
  simpa only [sub_add_cancel,add_zero] using hv.localGuards.add h



def BudgetAt (P : ℕ → Plan r k O) (V : O → Shape r)
    (S : ∀ i, (P i).Points p) (l : Filter ℕ) : Prop :=
      ∀ b : ℕ → ℝ, Tendsto b l (𝓝 0) →
      ∃ (n : ℕ → ℕ) (j : ∀ i, Fin (n i)), Tendsto (fun i => (n i:ℝ) * b i) l (𝓝 0) ∧
        let T := fun i => Tower.power (S i) (j i)
        ∃ (G : ∀ i, Geometry (T i)) (A : ∀ i, Connection (G i)) (δ C : ℝ),
          0 < δ ∧ δ ≤ 1 ∧ 0 ≤ C ∧ Remaining P V T G A δ C l

theorem combine_loss {P : ℕ → Plan r k O} {V : O → Shape r} {D : Presentation P L}
    {S : ∀ i, (P i).Points p} {b : ℕ → ℝ}
    (h : BudgetAt P V S l) (hpos : ∀ i, 0 < Atom.N (S i).dim)
    (hloss : Tendsto (fun i => (S i).error (D.v i) (D.u i)) l (𝓝 0))
    (hb : ∀ i, 0 ≤ b i) (hl : Tendsto b l (𝓝 0))
    (hg : ∀ i, Tower.GapBound (S i) V (b i)) :
    ∃ (T : ∀ i, (P i).Points p) (G : ∀ i, Geometry (T i)) (a : ∀ i, Connection (G i)) (δ C : ℝ),
      Tendsto (fun i => (T i).error (D.v i) (D.u i)) l (𝓝 0) ∧
      0 < δ ∧ δ ≤ 1 ∧ 0 ≤ C ∧ Budgets P V T G a δ C l := by
  let err := fun i => (S i).error (D.v i) (D.u i)
  have he : Filter.Tendsto err l (𝓝 0) := hloss
  have he0 : ∀ i, 0 ≤ err i := fun i =>
    expect_nonneg (fun _ _ => Test.pointLoss_nn _ _ _ _)
  obtain ⟨n,j,hn,G,a,δ,c,hδ,hδ',hc,hv⟩ :=
    h (fun i => b i + err i) (by simpa only [add_zero] using hl.add he)
  haveI hne : ∀ i, Nonempty (Atom.Pt (S i).dim) := fun i => by
    apply Fintype.card_pos_iff.mp
    have hp := hpos i
    unfold Atom.N at hp
    exact_mod_cast hp
  let Y := fun i => Tower.power (S i) (j i)
  have hnb : Tendsto (fun i => (n i:ℝ) * b i) l (𝓝 0) :=
    squeeze_zero (fun i => mul_nonneg (Nat.cast_nonneg _) (hb i))
      (fun i => mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (he0 i)) (Nat.cast_nonneg _)) hn
  refine ⟨Y,G,a,δ,c,?_,hδ,hδ',hc,remove_term hv ?_⟩
  · refine squeeze_zero (fun i => expect_nonneg (fun _ _ => Test.pointLoss_nn _ _ _ _))
      (fun i => ?_) hn
    exact (Tower.power_bound (S i) (j i) _ _).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hb i)) (Nat.cast_nonneg _))
  · exact Tower.result (T := Y) hnb (fun i => Tower.scaled (S i) (j i) (hg i)) G hc hv.valid

theorem combine {P : ℕ → Plan r k O} {V : O → Shape r} {D : Presentation P L}
    {M : MatrixData P p} {S : ∀ i, (P i).Points p} {d b : ℕ → ℝ}
    (h : BudgetAt P V S l) (hs : D.Readout M l S d)
    (hb : ∀ i, 0 ≤ b i) (hl : Tendsto b l (𝓝 0))
    (hg : ∀ i, Tower.GapBound (S i) V (b i)) :
    ∃ (T : ∀ i, (P i).Points p) (G : ∀ i, Geometry (T i)) (a : ∀ i, Connection (G i)) (δ C : ℝ),
      Tendsto (fun i => (T i).error (D.v i) (D.u i)) l (𝓝 0) ∧
      0 < δ ∧ δ ≤ 1 ∧ 0 ≤ C ∧ Budgets P V T G a δ C l := 
  combine_loss (D := D) h hs.positive hs.loss hb hl hg

end LinearTest.Framing
