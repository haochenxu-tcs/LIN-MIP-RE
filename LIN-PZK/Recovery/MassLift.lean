import Recovery.MassPhysical

/-! # Lifting scalar words to the three original pair spaces -/
noncomputable section
namespace LinearTest.PanelRepair.Atlas
open Star Finset Pruning Repair Filter ExpanderMass
open scoped Topology Classical BigOperators

variable {p : ℕ} [Fact p.Prime]

private theorem affine_shift {B C : Type} [AddCommGroup B] [Module (ZMod p) B]
    [AddCommGroup C] [Module (ZMod p) C] (e : B ≃ₗ[ZMod p] C)
    (f : C → ZMod p) (a : C) (h : AffineWord (fun x => f (a+e x))) :
    AffineWord f := by
  obtain ⟨T,c,he⟩ := h
  refine ⟨T.comp e.symm.toLinearMap,c-T (e.symm a),fun x => ?_⟩
  specialize he (e.symm (x-a))
  dsimp only at he
  rw [e.apply_symm_apply,show a+(x-a) = x by abel,map_sub,map_sub] at he
  rw [he]
  simp only [LinearMap.comp_apply,LinearEquiv.coe_coe]
  abel

section
variable {L X : Type} [Group L] [MulAction L X] [Fintype X] [Nonempty X]
    (P : Atlas p L X)

def lift (f : X → ZMod p) : P.source.Input := fun v w =>
  f ((P.j v.1).chart (v.2,w))

theorem read_lift (f : X → ZMod p) (x : X) (t : Tag) :
    P.source.value (P.lift f) (x,t) = f x := by
  obtain ⟨i,b⟩ := t
  obtain ⟨⟨v,w⟩,rfl⟩ := (P.j i).chart.surjective x
  exact P.source.evaluate_at (fun v _ w => P.lift f v w) ⟨i,v⟩ b w

def fails (f : X → ZMod p) (t : Tag) : Set X :=
  {x | ¬ AffineWord (fun d => f (P.move t d x))}

theorem test_lift (f : X → ZMod p) (x : X) (t : Tag) :
    P.source.evaluate (P.source.tested (P.lift f)) (x,t) ≤ ind (x ∈ P.fails f t) := by
  obtain ⟨i,b⟩ := t
  obtain ⟨⟨v,w⟩,rfl⟩ := (P.j i).chart.surjective x
  refine (P.source.evaluate_at (P.source.tested (P.lift f)) ⟨i,v⟩ b w).trans_le ?_
  cases b
  · apply ind_mono
    intro hn h
    apply hn
    let g := fun y => f ((P.j i).chart (v,w.1,y,w.2.2-w.2.1 • w.1+y • w.1))
    change AffineWord g
    apply affine_shift (P.lineMap i) g w.2.1
    have he (d : P.D (P.kind (i,false))) :
        g (w.2.1 + P.lineMap i d) = f (P.move (i,false) d ((P.j i).chart (v,w))) := by
      rw [P.lines]
      simp only [g,line,add_smul]
      congr 5
      abel
    simp only [he]
    exact h
  · apply ind_mono
    intro hn h
    apply hn
    let g := fun y => f ((P.j i).chart (v,y,w.2))
    change AffineWord g
    apply affine_shift (P.rowMap i) g w.1
    simpa only [P.rows,row] using h

theorem panel_bound (f : X → ZMod p) :
    P.source.panelRate (P.lift f) ≤ density {x | ∃ t, x ∈ P.fails f t} := by
  change (𝔼 i : (X × Tag), P.source.evaluate (P.source.tested (P.lift f)) i) ≤ _
  rw [← Corners.ChamberSlots.avg_ind,← univ_product_univ,expect_product]
  apply expect_le_expect
  intro x _
  apply expect_le univ_nonempty
  intro t _
  exact (P.test_lift f x t).trans (ind_mono fun h => ⟨t,h⟩)

theorem glue_bound (f : X → ZMod p) :
    P.source.glueRate (P.lift f) ≤ density {x | ∃ t, P.glue t x ≠ x} := by
  change (𝔼 i : (X × Tag), ind (P.source.value (P.lift f) i ≠
    P.source.value (P.lift f) (P.swap i))) ≤ _
  rw [← Corners.ChamberSlots.avg_ind,← univ_product_univ,expect_product]
  apply expect_le_expect
  intro x _
  apply expect_le univ_nonempty
  intro t _
  apply ind_mono
  intro h
  refine ⟨t,fun he => h ?_⟩
  change P.source.value _ (x,t) = P.source.value _ (P.glue t x,P.rev t)
  rw [P.read_lift,P.read_lift,he]

end

variable {L X : ℕ → Type} [∀ n, Group (L n)]
    [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)] [∀ n, MulAction (L n) (X n)]
    (P : ∀ n, Atlas p (L n) (X n))

theorem lift_rates (f : ∀ n, X n → ZMod p)
    (hg : ∀ t, Tendsto (fun n => density {x | (P n).glue t x ≠ x}) atTop (𝓝 0))
    (ht : ∀ t, Tendsto (fun n => density ((P n).fails (f n) t)) atTop (𝓝 0)) :
    Tendsto (fun n => (P n).source.glueRate ((P n).lift (f n))) atTop (𝓝 0) ∧
    Tendsto (fun n => (P n).source.panelRate ((P n).lift (f n))) atTop (𝓝 0) := by
  constructor
  · refine squeeze_zero (fun _ => expect_nonneg fun _ _ => (ind_mem _).1)
      (fun n => (P n).glue_bound (f n)) ?_
    exact vanishing_union _ (fun n t => {x | (P n).glue t x ≠ x}) (fun _ _ h => h) hg
  · refine squeeze_zero (fun n => (P n).source.panel_nn _) (fun n => (P n).panel_bound _) ?_
    exact vanishing_union _ (fun n t => (P n).fails (f n) t) (fun _ _ h => h) ht

end LinearTest.PanelRepair.Atlas
