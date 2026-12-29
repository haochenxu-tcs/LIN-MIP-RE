import Advance.QuotTests
import Recovery.MassTransfer

/-! Pass the readout's inverse-pullback second differences to ordinary
affine words on each root. All labels participate simultaneously because
their parameter space is finite, independent of the strategy index. -/
noncomputable section
set_option maxHeartbeats 450000
namespace LinearTest.Hon.FiniteImage
open Draw Test Words BitGame Parity Filter Atom Panel Generate Equiv Star ExpanderMass Finset
open scoped Classical Topology
attribute [local irreducible] System.time

variable {X : ℕ → Type} [∀ n, Fintype (X n)] {l : Filter ℕ}

def Usual (l : Filter ℕ) (B : ∀ n, X n → Prop) :=
  Tendsto (fun n => density {x | ¬B n x}) l (𝓝 0)

namespace Usual
variable {B E : ∀ n, X n → Prop}

theorem mono (h : Usual l B) (h' : ∀ n x, B n x → E n x) : Usual l E := by
  refine squeeze_zero (fun _ => density_nonneg _) ?_ h
  intro n
  unfold density
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  exact card_le_card (fun x hx => mem_points.mpr (fun hb => mem_points.mp hx (h' n x hb)))

theorem both (h : Usual l B) (h' : Usual l E) : Usual l (fun n x => B n x ∧ E n x) := by
  have ht := h.add h'
  rw [add_zero] at ht
  refine squeeze_zero (fun _ => density_nonneg _) ?_ ht
  intro n
  apply density_union_bound
  intro x hx
  exact or_iff_not_imp_left.mpr fun hh he => hx ⟨not_not.mp hh,he⟩

theorem all {I : Type} [Fintype I] {F : I → ∀ n, X n → Prop}
    (h : ∀ i, Usual l (F i)) : Usual l (fun n x => ∀ i, F i n x) := by
  refine squeeze_zero (fun _ => density_nonneg _) (fun n =>
    PanelRepair.union_bound _ (fun i => {x | ¬F i n x}) (fun _ hx => not_forall.mp hx)) ?_
  simpa only [sum_const_zero] using tendsto_finset_sum univ (fun i _ => h i)

theorem ofClose {u v : ∀ n, Perm (X n)} (h : Panel.Close l u v) :
    Usual l (fun n x => u n x = v n x) := h

end Usual

section AffineTests
variable {p : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
    (s : V → ∀ n, Perm (X n)) (c : ∀ n, X n → ZMod p)

omit [Fintype V] in
theorem inverse_pull (hm : ∀ u v, Panel.Close l
    (fun n => s u n * s v n) (s (u+v))) (hz : Panel.Close l (s 0) (fun _ => 1)) (u : V) :
    Panel.Close l (fun n => (s (-u) n)⁻¹) (s u) := by
  have he := hm (-u) u
  rw [neg_add_cancel] at he
  have ht := (Panel.Close.refl (fun n => (s (-u) n)⁻¹)).mul (he.trans hz).symm
  simpa only [mul_one,inv_mul_cancel_left] using ht

omit [Fintype V] in
theorem positive_diff (hm : ∀ u v, Panel.Close l
    (fun n => s u n * s v n) (s (u+v))) (hz : Panel.Close l (s 0) (fun _ => 1))
    (hd : ∀ u v, Tendsto (fun n => Atom.failure (Affine.delta (MonoidHom.id _) (s u n)
      (Affine.delta (MonoidHom.id _) (s v n) (c n)))) l (𝓝 0)) (u v : V) :
    Usual l (fun n x => c n (s (u+v) n x) - c n (s u n x) - c n (s v n x) +
      c n (s 0 n x) = 0) := by
  have hu := inverse_pull s hm hz u
  have hv := inverse_pull s hm hz v
  have huv := (hu.mul hv).trans (hm u v)
  have e : Usual l (fun n x => Affine.delta (MonoidHom.id _) (s (-v) n)
      (Affine.delta (MonoidHom.id _) (s (-u) n) (c n)) x = 0) := by
    apply Tendsto.congr' _ (hd (-v) (-u))
    filter_upwards with n
    unfold Atom.failure density
    congr 3
    ext x
    simp
  refine (e.both ((Usual.ofClose huv).both ((Usual.ofClose hu).both
      ((Usual.ofClose hv).both (Usual.ofClose hz))))).mono ?_
  rintro n x ⟨he,h₁,h₂,h₃,h₄⟩
  rw [Affine.delta_delta] at he
  simp only [MonoidHom.id_apply,h₁,h₂,h₃] at he
  rw [h₄]
  change c n (s (u+v) n x) - c n (s u n x) - c n (s v n x) + c n x = 0
  linear_combination he

theorem affine_test (hm : ∀ u v, Panel.Close l
    (fun n => s u n * s v n) (s (u+v))) (hz : Panel.Close l (s 0) (fun _ => 1))
    (hd : ∀ u v, Tendsto (fun n => Atom.failure (Affine.delta (MonoidHom.id _) (s u n)
      (Affine.delta (MonoidHom.id _) (s v n) (c n)))) l (𝓝 0)) :
    Usual l (fun n x => AffineWord (fun u => c n (s u n x))) := by
  have e := Usual.all (F:=fun u n x => ∀ v, c n (s (u+v) n x) - c n (s u n x) -
      c n (s v n x) + c n (s 0 n x) = 0) (fun u =>
    Usual.all (F:=fun v n x => c n (s (u+v) n x) - c n (s u n x) -
      c n (s v n x) + c n (s 0 n x) = 0) (positive_diff s c hm hz hd u))
  exact e.mono fun n x h => affine_of_diff _ h

end AffineTests
end LinearTest.Hon.FiniteImage
