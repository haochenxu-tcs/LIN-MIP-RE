import LinearTest.StabilizerPoint
import LinearTest.ComponentMatch

/-!
# Expansion forces a large free locus on the original points (P §5)

All averages use the old domain. The generator on the enlarged domain
only has to be a permutation for the concentration estimate. A uniform
separation bound for nonidentity elements rules out a large nontrivial
stabilizer class.
-/
noncomputable section
namespace LinearTest.Stabilizer
open Stability ExpanderMass Component Finset Equiv
open scoped Classical BigOperators

variable {H X Y I : Type} [Group H] [Fintype H] [Fintype X] [Fintype I]
  (π : H →* Perm Y) (e : X ↪ Y) (σ : I → Perm X) (T : I → Perm Y)

theorem density_fail {Z : Type} (g f : X → Z) :
    density {x | f x ≠ g x} = 𝔼 x, fail (g x) (f x) := by
  rw [density,points,Fintype.expect_eq_sum_div_card,← sum_boole]
  congr 1
  apply sum_congr rfl
  intro x _
  by_cases h : g x = f x
  · simp [h]
  · simp [fail_ne h,Ne.symm h]

theorem density_sub {s t : Set X} (h : s ⊆ t) : density s ≤ density t := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast card_le_card (show points s ⊆ points t from
    fun _ hx => mem_points.mpr (h (mem_points.mp hx)))

def total := ∑ i, error π e (σ i) (T i)

theorem cuts_bound : cuts σ (fun x => stab π (e x)) ≤ 2 * total π e σ T := by
  rw [cuts,total,mul_sum]
  apply sum_le_sum
  intro i _
  rw [density_fail]
  exact mean π e (σ i) (T i)

variable [Nonempty X] {h κ : ℝ} (hh : 0 < h) (he : Expands σ h)

include hh he

theorem concentration :
    ∃ A : Set H, 1 - density {x | stab π (e x) = A} ≤ 2 * total π e σ T / h := by
  letI : Fintype (Set H) := Fintype.ofFinite _
  obtain ⟨A,hA⟩ := large_fiber hh he (fun x => stab π (e x))
  exact ⟨A,hA.trans (div_le_div_of_nonneg_right (cuts_bound π e σ T) hh.le)⟩

theorem free_mass (hs : ∀ a : H, a ≠ 1 → density {x | π a (e x) = e x} ≤ κ)
    (hb : κ + 2 * total π e σ T / h < 1) :
    1 - density {x | Free π (e x)} ≤ 2 * total π e σ T / h := by
  obtain ⟨A,hA⟩ := concentration π e σ T hh he
  have hsub : {x | stab π (e x) = A} ⊆ {x | Free π (e x)} := by
    intro x hx a ha
    by_contra hn
    have ha' : a ∈ A := (show stab π (e x) = A from hx) ▸
      (show a ∈ stab π (e x) from ha)
    have hh' : {x | stab π (e x) = A} ⊆ {x | π a (e x) = e x} := by
      intro z hz
      change a ∈ stab π (e z)
      rw [show stab π (e z) = A from hz]
      exact ha'
    have hk := (density_sub hh').trans (hs a hn)
    linarith only [hA,hb,hk]
  exact (sub_le_sub_left (density_sub hsub) _).trans hA

theorem free_size [Fintype Y]
    (hs : ∀ a : H, a ≠ 1 → density {x | π a (e x) = e x} ≤ κ)
    (hb : κ + 2 * total π e σ T / h < 1) :
    (1 - 2 * total π e σ T / h) * Fintype.card X ≤
      (Fintype.card {y : Y // Free π y} : ℝ) := by
  have hm := free_mass π e σ T hh he hs hb
  have hl : 1 - 2 * total π e σ T / h ≤ density {x | Free π (e x)} := by linarith
  have hx : (0:ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  apply ((le_div_iff₀ hx).mp hl).trans
  rw [Fintype.card_subtype]
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn e
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _, mem_points.mp hx⟩
  · exact e.injective.injOn

end LinearTest.Stabilizer
