import Recovery.MassLift
import Recovery.MassApplication

/-! # The raw affine tests before pair repair control all corrected tests -/
noncomputable section
namespace LinearTest.PanelRepair.Template
open Star Atlas ExpanderMass Filter Finset Repair Pruning
open scoped Classical Topology BigOperators

variable {p : ℕ} [Fact p.Prime] {Q : Type} [Fintype Q] [Nonempty Q] (D : Template p Q)
    {L Y : ℕ → Type} [∀ n, Group (L n)] [∀ n, Fintype (L n)]
    [∀ n, Fintype (Y n)] [∀ n, Nonempty (Y n)] [∀ n, MulAction (L n) (Y n × Q)]
    (U : ∀ i n, D.J i → Equiv.Perm (Y n))

def Reads (P : ∀ n, Atlas p (L n) (Y n × Q)) : Prop :=
  ∀ t, ∃ e : ∀ n, D.D (D.kind t) ≃ₗ[ZMod p] (P n).D ((P n).kind t), ∀ d,
    Tendsto (fun n => density {x | (P n).move t (e n d) x ≠ D.read U n ⟨t,d⟩ x})
      atTop (𝓝 0)

def input (f : ∀ n, Y n → ZMod p) (t : Tag) (n : ℕ) : Set (Y n) :=
  {y | ¬AffineWord (fun d => f n (U t.1 n (D.translation t d) y))}

def GoodInput (f : ∀ n, Y n → ZMod p) : Prop :=
  ∀ t, Tendsto (fun n => density (D.input U f t n)) atTop (𝓝 0)

omit [∀ n, Fintype (L n)] [∀ n, Nonempty (Y n)] in
theorem track_rates (P : ∀ n, Atlas p (L n) (Y n × Q)) (hr : D.Reads U P)
    (f : ∀ n, Y n → ZMod p) (ht : D.GoodInput U f) (t : Tag) :
    Tendsto (fun n => density ((P n).fails (f n ∘ Prod.fst) t)) atTop (𝓝 0) := by
  obtain ⟨e,he⟩ := hr t
  haveI : Fintype (D.D (D.kind t)) := by
    obtain ⟨i,b⟩ := t
    cases b
    · exact Fintype.ofEquiv _ (D.lineMap i).toEquiv.symm
    · exact Fintype.ofEquiv _ (D.rowMap i).toEquiv.symm
  let B := fun n => {x : Y n × Q | x.1 ∈ D.input U f t n}
  let C := fun n => {x : Y n × Q | ∃ d, (P n).move t (e n d) x ≠ D.read U n ⟨t,d⟩ x}
  have hb : Tendsto (fun n => density (B n)) atTop (𝓝 0) := by
    apply (ht t).congr'
    filter_upwards with n
    rw [← Corners.ChamberSlots.avg_ind,← Corners.ChamberSlots.avg_ind,
      ← univ_product_univ,expect_product]
    exact expect_congr rfl fun _ _ => (Fintype.expect_const _).symm
  have hc : Tendsto (fun n => density (C n)) atTop (𝓝 0) :=
    vanishing_union _ (fun n d => {x | (P n).move t (e n d) x ≠ D.read U n ⟨t,d⟩ x})
      (fun _ _ h => h) he
  have hu := hb.add hc
  rw [add_zero] at hu
  refine squeeze_zero (fun _ => density_nonneg _) ?_ hu
  intro n
  apply density_union_bound
  intro x hx
  by_cases h : x ∈ C n
  · exact Or.inr h
  left
  intro ha
  apply hx
  obtain ⟨T,c,ha'⟩ := ha
  refine ⟨T.comp (e n).symm.toLinearMap,c,fun d => ?_⟩
  have hm : (P n).move t (e n ((e n).symm d)) x = D.read U n ⟨t,(e n).symm d⟩ x :=
    not_not.mp fun h' => h ⟨_,h'⟩
  rw [LinearEquiv.apply_symm_apply] at hm
  exact (congrArg (f n ∘ Prod.fst) hm).trans (ha' _)

omit [∀ n, Nonempty (Y n)] in
theorem realize_reads (A : ∀ n, Free (L n) (Y n))
    (hb : ∀ n (a : L n) (x : Y n × Q), a • x = ((A n).act a x.1,x.2))
    (hc : ∀ i n a h x, U i n h ((A n).act a x) = (A n).act a (U i n h x))
    (ht : ∀ i h k, Tendsto (fun n => density
      {x | U i n h (U i n k x) ≠ U i n (h*k) x}) atTop (𝓝 0))
    (hm : D.Common U) :
    ∃ P : ∀ n, Atlas p (L n) (Y n × Q), D.Tracks U P ∧ D.Reads U P := by
  choose R hR he using fun i => diagonal_sequence A (D.quotient i) (U i) (hc i) (ht i)
  have ha (i : Fin 3) (n : ℕ) (a : L n) (x : Y n × Q) :
      (R i n).act (a,1) x = a • x := (hR i n a x).trans (hb n a x).symm
  choose e hcom hmatch hclose using D.align U R ha he hm
  let P := fun n => D.glued (fun i => R i n) (fun i => ha i n) (fun t => e t n)
    (fun t => hcom t n) (fun t => hmatch t n)
  refine ⟨P,⟨fun n i => rfl,fun _ => rfl,orient_close (fun n t => e t n) hclose,?_⟩,?_⟩
  · intro k
    exact ⟨fun n => (R k.1.1 n).perm (1,D.translation k.1 k.2),
      fun n x => ⟨k.2,rfl⟩,he _ _⟩
  · exact fun t => ⟨fun _ => LinearEquiv.refl _ _,fun d => he t.1 (D.translation t d)⟩

end LinearTest.PanelRepair.Template
