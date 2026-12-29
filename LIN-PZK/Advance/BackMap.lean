import Advance.LocalResult
/-! Projecting the slightly larger edited space back to the original points.
New points are spread injectively across the old points to keep exact,
uniform pointwise coverage, even when the original cells are very large. -/
noncomputable section
namespace LinearTest.Expand
open PanelRepair Filter Finset ExpanderMass Pruning Equiv Repair BitGame
open scoped BigOperators Topology Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 360000

section
variable {X Z : Type} [Fintype X] [Fintype Z] [Nonempty X] (e : X ↪ Z)

def extra (h : Fintype.card Z ≤ 2*Fintype.card X) : ↥(Set.range e)ᶜ ↪ X :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_compl_set,Set.card_range_of_injective e.injective]
    omega))

def back (z : Z) : X :=
  if hz : z ∈ Set.range e then Function.invFun e z
  else if h : Fintype.card Z ≤ 2*Fintype.card X then extra e h ⟨z,hz⟩
  else Classical.arbitrary X

theorem back_inv (x : X) : back e (e x) = x := by
  rw [back,dif_pos (Set.mem_range_self x)]
  exact Function.leftInverse_invFun e.injective x

theorem back_two (h : Fintype.card Z ≤ 2*Fintype.card X) {x y : Z}
    (he : back e x = back e y) (ht : (x ∈ Set.range e) ↔ (y ∈ Set.range e)) : x = y := by
  by_cases hx : x ∈ Set.range e
  · obtain ⟨b,rfl⟩ := ht.mp hx
    obtain ⟨a,rfl⟩ := hx
    rwa [back_inv,back_inv,← e.injective.eq_iff] at he
  · rw [back,dif_neg hx,dif_pos h,back,dif_neg (mt ht.mpr hx),dif_pos h] at he
    exact congrArg Subtype.val ((extra e h).injective he)

theorem back_count {Y : Type} [Fintype Y] (j : Y ↪ Z)
    (h : Fintype.card Z ≤ 2*Fintype.card X) {Ω : Type} (v : X ↪ Ω) (w : Ω) :
    (∑ y, if v (back e (j y)) = w then (1:ℝ) else 0) ≤ 2 := by
  let A := univ.filter (fun y => v (back e (j y)) = w)
  let f := fun y : Y => decide (j y ∈ Set.range e)
  have hi : Set.InjOn f ↑A := by
    intro y hy y' hy' hf
    have h₁ := (mem_filter.mp hy).2
    have h₂ := (mem_filter.mp hy').2
    exact j.injective (back_two e h (v.injective (h₁.trans h₂.symm))
      (by simpa [f] using hf))
  have hb : A.card ≤ 2 := by
    rw [← card_image_iff.mpr hi]
    simpa using card_le_univ (A.image f)
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast hb

end
namespace Ready
variable {J I : Type} [Fintype I] {X : ℕ → Type} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    {ε : ℕ → ℝ} {σ : ∀ i, I → Perm (X i)}
    {M : ∀ i, Marks J I (X i) (σ i) (ε i)} {h : ℝ} {k : ℕ}
    (D : Ready M h k) {p : ℕ} [Fact p.Prime]
    (S : ∀ n, Slice ↥(D.Y n) (M (n+k)).A p)
    {c : ℝ} (hv : ∀ n, (S n).Valid (D.act n) c)
    (ht : Tendsto (fun n => (S n).retained) atTop (𝓝 1))

def toOld (n : ℕ) : ↥(D.Y n) → X (n+k) := back (D.e n) ∘ D.z n

theorem large : ∀ᶠ n in atTop, Fintype.card (D.Z n) ≤ 2*Fintype.card (X (n+k)) ∧
    (Fintype.card (X (n+k)) : ℝ) ≤ 2*Fintype.card ↥(D.Y n) := by
  filter_upwards [D.ratio.eventually_lt_const (show (1:ℝ) < 2 by norm_num),
    D.cover.eventually_const_lt (by norm_num : (1:ℝ)/2 < 1)] with n hn hh
  haveI : Nonempty (D.Z n) := ⟨(D.ne n).choose⟩
  have he : Fintype.card ↥(D.Y n) = (points (D.Y n)).card := Fintype.card_subtype _
  rw [density,← he] at hh
  constructor
  · exact_mod_cast ((div_lt_iff₀ (by positivity)).mp hn).le
  · have h₁ : (Fintype.card (X (n+k)):ℝ) ≤ Fintype.card (D.Z n) := by
      exact_mod_cast Fintype.card_le_of_embedding (D.e n)
    have h₂ := (lt_div_iff₀ (by positivity)).mp hh
    linarith

end Ready
end LinearTest.Expand
