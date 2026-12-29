import Advance.TransCutSignal
import LinearTest.RankSelection

/-! Domination of the unconditional patch law after conditioning on
the signal-bearing components. The conditional component size cancels
against the vertex weight before using the lower bound on total weight. -/
noncomputable section
namespace LinearTest.Expand.Stage.Cut
open ExpanderMass Finset BitGame
open scoped Classical BigOperators
variable {G I Ω : Type} [Fintype I] [Fintype Ω] {a : I → G} {h : ℝ} {p : ℕ}
    (s : Stage a h Ω) (f : Ω → ZMod p) (α : ℝ)

theorem signal_at_most_one (z : Ω) {i j : Cut.Signal s f α}
    (hi : z ∈ i.val.val) (hj : z ∈ j.val.val) : i = j := by
  apply Subtype.ext
  apply Subtype.ext
  exact (s.component i.val ⟨z,hi⟩).symm.trans (s.component j.val ⟨z,hj⟩)

theorem signal_weight_cancel (ht : 1/288 ≤ Cut.signalTotal s f α) (j : Cut.Signal s f α) :
    Cut.signalWeight s f α j * (8 / (Fintype.card (s.Space j.val) : ℝ)) ≤
      2304 / Fintype.card Ω := by
  have hc : Fintype.card (s.Space j.val) = (points j.val.val).card :=
    Fintype.card_subtype (· ∈ j.val.val)
  have ht' : 0 < Cut.signalTotal s f α := lt_of_lt_of_le (by norm_num) ht
  have hn : 0 < (Fintype.card (s.Space j.val) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hm : 8 / Cut.signalTotal s f α ≤ 2304 := (div_le_iff₀ ht').mpr (by linarith only [ht])
  rw [signalWeight,density,← hc]
  refine le_trans ?_ (div_le_div_of_nonneg_right hm (Nat.cast_nonneg (Fintype.card Ω)))
  rw [div_right_comm (Fintype.card (s.Space j.val) : ℝ),div_mul_eq_mul_div]
  apply le_of_eq
  congr 1
  rw [div_mul_div_comm,mul_comm (Fintype.card (s.Space j.val) : ℝ),
    mul_div_mul_right _ _ hn.ne']

theorem signal_coverage (ht : 1/288 ≤ Cut.signalTotal s f α)
    (F : Cut.Signal s f α → Ω → ℝ)
    (hF : ∀ j z, F j z ≤ if z ∈ j.val.val then 8 / (Fintype.card (s.Space j.val) : ℝ) else 0)
    (z : Ω) : ∑ j, Cut.signalWeight s f α j * F j z ≤ 2304 / Fintype.card Ω := by
  refine (sum_le_sum (s := univ) (fun j _ =>
    mul_le_mul_of_nonneg_left (hF j z) (Cut.signalWeight_nonneg s f α j))).trans ?_
  by_cases he : ∃ j : Cut.Signal s f α, z ∈ j.val.val
  · obtain ⟨i,hi⟩ := he
    rw [sum_eq_single_of_mem i (mem_univ i),if_pos hi]
    · exact Cut.signal_weight_cancel s f α ht i
    · intro j _ hji
      rw [if_neg (fun hj => hji (Cut.signal_at_most_one s f α z hj hi)),mul_zero]
  · push_neg at he
    simp only [if_neg (he _),mul_zero,sum_const_zero]
    positivity

section Patch
variable {A : Type} [Fintype A] [DecidableEq A] {d : A → ℕ} [Fact p.Prime]
    (s : Stage a h (Atom.Pt d)) (f : Atom.Pt d → ZMod p) (α : ℝ)
    (ht : 1/288 ≤ Cut.signalTotal s f α)
    {X B : Cut.Signal s f α → Type} [∀ j, Fintype (X j)] [∀ j, CommGroup (B j)]
    (D : ∀ j, X j → Patch (Atom.Pt d) (B j) p)
include ht

theorem signal_mixture_avg (hD : ∀ j z,
    (𝔼 x, 𝔼 i, if (D j x).link i = z then (1:ℝ) else 0) ≤
      if z ∈ j.val.val then 8 / (Fintype.card (s.Space j.val) : ℝ) else 0) :
    MixtureCoverage (Cut.signalWeight s f α) D 2304 :=
  Cut.signal_coverage s f α ht (fun j z => 𝔼 x, 𝔼 i, if (D j x).link i = z then (1:ℝ) else 0) hD

theorem signal_mixture (hD : ∀ j x z,
    (𝔼 i, if (D j x).link i = z then (1:ℝ) else 0) ≤
      if z ∈ j.val.val then 8 / (Fintype.card (s.Space j.val) : ℝ) else 0) :
    MixtureCoverage (Cut.signalWeight s f α) D 2304 := by
  apply Cut.signal_mixture_avg s f α ht D
  intro j z
  cases isEmpty_or_nonempty (X j) with
  | inl he =>
    rw [Finset.univ_eq_empty,Finset.expect_empty]
    split
    · exact div_nonneg (by norm_num) (Nat.cast_nonneg _)
    · exact le_rfl
  | inr hn => exact expect_le univ_nonempty fun x _ => hD j x z

end Patch
end LinearTest.Expand.Stage.Cut
