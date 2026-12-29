import Advance.TransRegroup
import Advance.TransCoverage

/-! Regrouping the chosen cells into ranks, including rank-dependent
patch groups. All bounds are unchanged by regrouping. -/
noncomputable section
namespace LinearTest.Expand
open Finset BitGame ExpanderMass
open scoped Classical BigOperators

namespace Regroup
variable {I R : Type} (rank : I → R) (m : I → ℕ)

def key (i : I) : Ranks rank := ⟨rank i,Set.mem_range_self i⟩

def copy (i : I) (x : Fin (m i)) : X rank m (key rank i) := ⟨⟨i,rfl⟩,x⟩

theorem mixture_dependent [Fintype I] [DecidableEq R] (F : ∀ j, X rank m j → ℝ) :
    (∑ j, weight rank m j * (𝔼 x, F j x)) =
    ∑ i, ((m i : ℝ) / (∑ k, (m k : ℝ))) *
      (𝔼 x, F (key rank i) (copy rank m i x)) := by
  have he (j : Ranks rank) (x : X rank m j) :
      F (key rank x.1.val) (copy rank m x.1.val x.2) = F j x := by
    rcases j with ⟨j,hj⟩
    rcases x with ⟨⟨i,hi⟩,x⟩
    change rank i = j at hi
    subst j
    rfl
  simpa only [he] using mixture_indexed rank m
    (fun i x => F (key rank i) (copy rank m i x))

end Regroup

namespace Stage
open Regroup
variable {G I R Ω : Type} [Fintype I] [Fintype Ω] {a : I → G} {h : ℝ} {p : ℕ}
    (s : Stage a h Ω) (f : Ω → ZMod p)

abbrev signalSize (j : s.Signal f) := Fintype.card (s.Space j.val)

theorem signal_size_pos (j : s.Signal f) : 0 < s.signalSize f j := Fintype.card_pos

theorem signal_size_eq (j : s.Signal f) :
    s.signalWeight f j = (s.signalSize f j : ℝ) / (∑ i, (s.signalSize f i : ℝ)) := by
  have hΩ : Nonempty Ω := ⟨(s.ne j.val.val j.val.property).choose⟩
  have hc (i : s.Signal f) : density i.val.val = (s.signalSize f i : ℝ) / Fintype.card Ω := by
    have he : s.signalSize f i = (points i.val.val).card := Fintype.card_subtype (· ∈ i.val.val)
    rw [density,he]
  simp only [signalWeight,signalTotal,hc,← sum_div]
  exact div_div_div_cancel_right₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) _ _

variable [DecidableEq R] (rank : s.Signal f → R)

theorem signal_regroup (g : s.Signal f → ℝ) :
    (∑ j, weight rank (s.signalSize f) j *
      (𝔼 x : X rank (s.signalSize f) j, g x.1.val)) =
    ∑ i, s.signalWeight f i * g i := by
  rw [mixture rank (s.signalSize f) (s.signal_size_pos f) g]
  simp only [s.signal_size_eq f]

theorem signal_regroup_all (F : ∀ j, X rank (s.signalSize f) j → ℝ) :
    (∑ j, weight rank (s.signalSize f) j * (𝔼 x, F j x)) =
    ∑ i, s.signalWeight f i *
      (𝔼 x, F (key rank i) (copy rank (s.signalSize f) i x)) := by
  rw [mixture_dependent]
  simp only [s.signal_size_eq f]

theorem signal_rank_coverage (ht : 1/288 ≤ s.signalTotal f)
    (r : s.Signal f → R) (F : ∀ j, X r (s.signalSize f) j → Ω → ℝ)
    (hF : ∀ j x z, F j x z ≤ if z ∈ x.1.val.val.val then
      8 / (s.signalSize f x.1.val : ℝ) else 0) (z : Ω) :
    ∑ j, weight r (s.signalSize f) j * (𝔼 x, F j x z) ≤ 2304 / Fintype.card Ω := by
  rw [s.signal_regroup_all f r (fun j x => F j x z)]
  apply s.signal_coverage f ht (fun i z =>
    𝔼 x, F (key r i) (copy r (s.signalSize f) i x) z)
  intro i y
  haveI : Nonempty (Fin (s.signalSize f i)) := ⟨⟨0,s.signal_size_pos f i⟩⟩
  exact expect_le univ_nonempty fun x _ => hF _ (copy r (s.signalSize f) i x) y

section Patch
variable {A : Type} [Fintype A] [DecidableEq A] {d : A → ℕ} [Fact p.Prime]
    (s : Stage a h (Atom.Pt d)) (f : Atom.Pt d → ZMod p)
    (ht : 1/288 ≤ s.signalTotal f) (r : s.Signal f → R)
    {B : Ranks r → Type} [∀ j, CommGroup (B j)]
    (D : ∀ j, X r (s.signalSize f) j → Patch (Atom.Pt d) (B j) p)

include ht in
theorem signal_rank_mixture (hD : ∀ j x z,
    (𝔼 i, if (D j x).link i = z then (1:ℝ) else 0) ≤
      if z ∈ x.1.val.val.val then 8 / (s.signalSize f x.1.val : ℝ) else 0) :
    MixtureCoverage (weight r (s.signalSize f)) D 2304 :=
  s.signal_rank_coverage f ht r
    (fun j x z => 𝔼 i, if (D j x).link i = z then (1:ℝ) else 0) hD

end Patch
end Stage
end LinearTest.Expand
