import Advance.AcrossFits
import Advance.AcrossTheta
import Recovery.MassSlots

/-! # Two-way mask input on every matched pair of a fixed path.
An ambient color check is tracked in just one direction. The reverse
estimate follows from the near bijection and the same two labels. -/
noncomputable section
namespace LinearTest.Path.Network
open Equiv Filter ExpanderMass Expand Hon.FiniteImage Test Atom
open scoped Classical Topology
set_option maxHeartbeats 220000

variable {Γ I D H : Type} [Group Γ] [Fintype I] {a : I → Γ} {h : ℝ}
    {X : ℕ → Type} [∀ i, Fintype (X i)] {l : Filter ℕ}
    {T : Tower a h X l} {δ : ℕ → ℝ} {U : ∀ i, D → Perm (X i)}
    (N : Network T U δ)

abbrev actCenter (i : ℕ) (A : (T.S i).Cell)
    (x : twoCenter (N.G.L i A).H) : Perm ((T.S i).Space A) :=
  (N.G.L i A).u x.val

abbrev testsAt (w : W D) (F : ∀ i, X i → H) (t : ℝ) (i : ℕ)
    (A B : (T.S i).Cell) : Prop :=
  let e := Function.Embedding.subtype (· ∈ A.val)
  let f := Function.Embedding.subtype (· ∈ B.val)
  let P := N.actCenter i A
  let Q := N.actCenter i B ∘ N.theta i w A B
  Fits e f (execute U w i) (F i) P Q t ∧ Fits f e (execute U w i)⁻¹ (F i) Q P t

theorem tests_seq (w : W D) (F : ∀ i, X i → H)
    (hc : T.Tracks (fun i x => LinearTest.Repair.ind (F i (execute U w i x) ≠ F i x)))
    {t : ℝ} (ht : 0 < t) {r : ℕ → ℕ} (hr : Tendsto r atTop l)
    {A B : ∀ n, (T.S (r n)).Cell}
    (hp : ∀ᶠ n in atTop, (T.S (r n)).Chain (U (r n)) (δ (r n)) w (A n) (B n)) :
    ∀ᶠ n in atTop, N.testsAt w F t (r n) (A n) (B n) := by
  let P := fun n => N.actCenter (r n) (A n)
  let Q := fun n => N.actCenter (r n) (B n) ∘ N.theta (r n) w (A n) (B n)
  refine (N.link hr hp).both (P:=P) (Q:=Q) (F:=fun n => F (r n)) ?_
    (fun x => N.center_square hr hp x) ht
  apply Metric.tendsto_nhds.mpr
  intro b hb
  filter_upwards [hr.eventually (hc b hb)] with n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (density_nonneg _),← Pruning.Corners.ChamberSlots.avg_ind]
  exact hn (A n)

theorem tests [l.IsCountablyGenerated] (w : W D) (F : ∀ i, X i → H)
    (hc : T.Tracks (fun i x => LinearTest.Repair.ind (F i (execute U w i x) ≠ F i x)))
    {t : ℝ} (ht : 0 < t) :
    ∀ᶠ i in l, ∀ A B, (T.S i).Chain (U i) (δ i) w A B → N.testsAt w F t i A B :=
  all_pairs fun _ hr _ _ hp => N.tests_seq w F hc ht hr hp

end LinearTest.Path.Network
