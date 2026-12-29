import Advance.TransRank
import Advance.TransCutCoverage

/-! Regrouping the chosen cells into ranks, including rank-dependent
patch groups. All bounds are unchanged by regrouping. -/
noncomputable section
namespace LinearTest.Expand
open Finset BitGame ExpanderMass
open scoped Classical BigOperators

namespace Stage.Cut
open Regroup
variable {G I R Ω : Type} [Fintype I] [Fintype Ω] {a : I → G} {h : ℝ} {p : ℕ}
    (s : Stage a h Ω) (f : Ω → ZMod p) (α : ℝ)

abbrev signalSize (j : Cut.Signal s f α) := Fintype.card (s.Space j.val)

theorem signal_size_pos (j : Cut.Signal s f α) : 0 < Cut.signalSize s f α j := Fintype.card_pos

theorem signal_size_eq (j : Cut.Signal s f α) :
    Cut.signalWeight s f α j = (Cut.signalSize s f α j : ℝ) / (∑ i, (Cut.signalSize s f α i : ℝ)) := by
  have hΩ : Nonempty Ω := ⟨(s.ne j.val.val j.val.property).choose⟩
  have hc (i : Cut.Signal s f α) : density i.val.val = (Cut.signalSize s f α i : ℝ) / Fintype.card Ω := by
    have he : Cut.signalSize s f α i = (points i.val.val).card := Fintype.card_subtype (· ∈ i.val.val)
    rw [density,he]
  simp only [signalWeight,signalTotal,hc,← sum_div]
  exact div_div_div_cancel_right₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) _ _

variable [DecidableEq R] (rank : Cut.Signal s f α → R)

theorem signal_regroup (g : Cut.Signal s f α → ℝ) :
    (∑ j, weight rank (Cut.signalSize s f α) j *
      (𝔼 x : X rank (Cut.signalSize s f α) j, g x.1.val)) =
    ∑ i, Cut.signalWeight s f α i * g i := by
  rw [mixture rank (Cut.signalSize s f α) (Cut.signal_size_pos s f α) g]
  simp only [Cut.signal_size_eq s f α]

theorem signal_regroup_all (F : ∀ j, X rank (Cut.signalSize s f α) j → ℝ) :
    (∑ j, weight rank (Cut.signalSize s f α) j * (𝔼 x, F j x)) =
    ∑ i, Cut.signalWeight s f α i *
      (𝔼 x, F (key rank i) (copy rank (Cut.signalSize s f α) i x)) := by
  rw [mixture_dependent]
  simp only [Cut.signal_size_eq s f α]

theorem signal_rank_coverage (ht : 1/288 ≤ Cut.signalTotal s f α)
    (r : Cut.Signal s f α → R) (F : ∀ j, X r (Cut.signalSize s f α) j → Ω → ℝ)
    (hF : ∀ j x z, F j x z ≤ if z ∈ x.1.val.val.val then
      8 / (Cut.signalSize s f α x.1.val : ℝ) else 0) (z : Ω) :
    ∑ j, weight r (Cut.signalSize s f α) j * (𝔼 x, F j x z) ≤ 2304 / Fintype.card Ω := by
  rw [Cut.signal_regroup_all s f α r (fun j x => F j x z)]
  apply Cut.signal_coverage s f α ht (fun i z =>
    𝔼 x, F (key r i) (copy r (Cut.signalSize s f α) i x) z)
  intro i y
  haveI : Nonempty (Fin (Cut.signalSize s f α i)) := ⟨⟨0,Cut.signal_size_pos s f α i⟩⟩
  exact expect_le univ_nonempty fun x _ => hF _ (copy r (Cut.signalSize s f α) i x) y

section Patch
variable {A : Type} [Fintype A] [DecidableEq A] {d : A → ℕ} [Fact p.Prime]
    (s : Stage a h (Atom.Pt d)) (f : Atom.Pt d → ZMod p) (α : ℝ)
    (ht : 1/288 ≤ Cut.signalTotal s f α) (r : Cut.Signal s f α → R)
    {B : Ranks r → Type} [∀ j, CommGroup (B j)]
    (D : ∀ j, X r (Cut.signalSize s f α) j → Patch (Atom.Pt d) (B j) p)

include ht in
theorem signal_rank_mixture (hD : ∀ j x z,
    (𝔼 i, if (D j x).link i = z then (1:ℝ) else 0) ≤
      if z ∈ x.1.val.val.val then 8 / (Cut.signalSize s f α x.1.val : ℝ) else 0) :
    MixtureCoverage (weight r (Cut.signalSize s f α)) D 2304 :=
  Cut.signal_rank_coverage s f α ht r
    (fun j x z => 𝔼 i, if (D j x).link i = z then (1:ℝ) else 0) hD

end Patch
end Stage.Cut
end LinearTest.Expand
