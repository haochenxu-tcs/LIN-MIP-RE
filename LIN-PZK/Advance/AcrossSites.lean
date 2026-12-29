import Advance.AcrossTests
import Advance.AcrossSiteCost

/-! # Uniform transfer of site errors on every chain of a fixed word -/
noncomputable section
namespace LinearTest.Path.Network
open Equiv Filter ExpanderMass Expand Hon.FiniteImage Test Atom
open scoped Classical Topology
set_option maxHeartbeats 145000

variable {Γ I D : Type} [Group Γ] [Fintype I] {a : I → Γ} {h : ℝ}
    {X : ℕ → Type} [∀ i, Fintype (X i)] {l : Filter ℕ}
    {T : Tower a h X l} {δ : ℕ → ℝ} {U : ∀ i, D → Perm (X i)}
    (N : Network T U δ)

abbrev sitesAt (w : W D) (t : ℝ) (i : ℕ) (A B : (T.S i).Cell) : Prop :=
  let e := Function.Embedding.subtype (· ∈ A.val)
  let f := Function.Embedding.subtype (· ∈ B.val)
  let P := N.actCenter i A
  let Q := N.actCenter i B ∘ N.theta i w A B
  Sites e f (execute U w i) P Q t ∧ Sites f e (execute U w i)⁻¹ Q P t

theorem sites_seq (w : W D) {t : ℝ} (ht : 0 < t) {r : ℕ → ℕ} (hr : Tendsto r atTop l)
    {A B : ∀ n, (T.S (r n)).Cell}
    (hp : ∀ᶠ n in atTop, (T.S (r n)).Chain (U (r n)) (δ (r n)) w (A n) (B n)) :
    ∀ᶠ n in atTop, N.sitesAt w t (r n) (A n) (B n) :=
  (N.link hr hp).site_pair (P:=fun n => N.actCenter (r n) (A n))
    (Q:=fun n => N.actCenter (r n) (B n) ∘ N.theta (r n) w (A n) (B n))
    (fun x => N.center_square hr hp x) ht

theorem site_costs [l.IsCountablyGenerated] (w : W D) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ i in l, ∀ A B, (T.S i).Chain (U i) (δ i) w A B → N.sitesAt w t i A B :=
  all_pairs fun _ hr _ _ hp => N.sites_seq w ht hr hp

end LinearTest.Path.Network
