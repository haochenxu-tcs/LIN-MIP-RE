import Advance.LineNormal
import Advance.AcrossCoverage

/-! # The actual normalizers on the repaired network, P pp. 19–20

One ambient model, with every original point, simultaneously controls
every fixed word. Uniformity over all contractions or signs is inside
the eventual quantifier, while the word is fixed outside it. -/
noncomputable section
namespace LinearTest.Path.Network
open Equiv Filter ExpanderMass PanelRepair Expand Hon.FiniteImage Test Atom
open scoped Classical Topology
set_option maxHeartbeats 200000
set_option synthInstance.maxSize 4096

variable {Γ I D J : Type} [Group Γ] [Fintype I] {a : I → Γ} {h : ℝ}
    {X : ℕ → Type} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] {l : Filter ℕ}
    {T : Tower a h X l} {δ η : ℕ → ℝ} {U : ∀ i, D → Perm (X i)}
    (N : Network T U δ) (hG : Regulated N.G η) (z : ∀ i, J → Perm (X i))
    {r : ℕ → ℕ} {ε : ℕ → ℝ} (R : N.Sheet hG z r ε)

private theorem small_total {Z : Type} {α β : Fintype Z} {s : Set Z} {t : ℝ}
    (h : @density Z α s ≤ t/16) :
    4 * (@density Z β s + 3 * (t/16)) ≤ t := by
  rw [Subsingleton.elim β α]
  linarith

theorem normalizes (he : ∀ i, 0 < ε i) (ht : Tendsto ε atTop (𝓝 0))
    (hr : Tendsto r atTop l) (w : W D) {t : ℝ} (hp : 0 < t) :
    ∀ᶠ i in atTop, NormalizesShifts (N.embed hG z R i)
      (fun A => (R i A).act) (N.step hG z R w i) t := by
  let b := t/16
  have hb : 0 < b := by unfold b; positivity
  have hm := N.covers_word hG z R he ht hr w
  have hd := N.matching.vanishes.comp hr
  filter_upwards [N.global_error hG z R ht hr w hb,hm.eventually_le_const hb,
    hd.eventually_le_const (by norm_num : (0:ℝ)<1/2)] with i hi hm' hd'
  haveI : ∀ A, Nonempty ↥(R i A).Y := fun A => (R i A).ne.to_subtype
  haveI : Nonempty (N.Extended hG z R i) :=
    ⟨Store.old _ (R i) (Classical.arbitrary (X (r i)))⟩
  refine normalize_partial (Store.separate _ (R i)) (fun A => (R i A).act)
    (N.step hG z R w i) ((T.S (r i)).Chain (U (r i)) (δ (r i)) w)
    (fun _ _ _ h₁ h₂ => h₁.left h₂ hd') hb.le ?_ ?_
  · intro A B h
    obtain ⟨θ,_,hθ⟩ := hi A B h
    exact ⟨θ,fun a => (hθ a).le⟩
  · unfold unmatched Halo.omitted at hm'
    exact small_total hm'

end LinearTest.Path.Network
