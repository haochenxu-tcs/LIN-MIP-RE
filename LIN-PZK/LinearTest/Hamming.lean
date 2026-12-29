import LinearTest.Distance
import LinearTest.ExpanderMass

/-!
# Normalized Hamming distance and centralizer defects (P J.3)

The disagreement set can lose a point across a generator edge only
where one of the two permutation commutators fails. We count directed
edges with the same label multiplicities as in the expansion inequality.
-/
noncomputable section
namespace LinearTest.Hamming
open Finset Equiv ExpanderMass
open scoped Classical

variable {I X : Type*} [Fintype I] [Fintype X]

def d (b c : Perm X) : ℝ := density {x | b x ≠ c x}

theorem invariant : BiInvariant (d (X := X)) := by
  constructor
  · intro b
    simp [d,density,points]
  · intro b c
    unfold d
    congr 1
    ext i
    exact ne_comm
  · intro b c f
    apply density_union_bound
    intro i hi
    exact or_iff_not_imp_left.mpr fun hc h => hi ((not_not.mp hc).trans h)
  · intro f b c
    unfold d
    congr 1
    ext i
    simp only [Set.mem_setOf_eq,Equiv.Perm.mul_apply,Ne,f.injective.eq_iff]
  · intro f b c
    unfold d density
    apply congrArg (fun k : ℕ => (k : ℝ) / Fintype.card X)
    apply card_bijective f f.bijective
    intro i
    rw [mem_points,mem_points]
    rfl

theorem d_eq_zero {b c : Perm X} : d b c = 0 ↔ b = c := by
  refine ⟨fun h => ?_,fun h => h ▸ invariant.self _⟩
  ext i
  by_contra hi
  haveI : Nonempty X := ⟨i⟩
  have hp : (points {x | b x ≠ c x}).Nonempty := ⟨i,mem_points.mpr hi⟩
  have hn : 0 < d b c :=
    div_pos (Nat.cast_pos.mpr (card_pos.mpr hp)) (Nat.cast_pos.mpr Fintype.card_pos)
  exact hn.ne' h

theorem d_le_one (b c : Perm X) : d b c ≤ 1 := by
  cases isEmpty_or_nonempty X
  · simp [d,density]
  · exact density_le_one _

def defect (σ : I → Perm X) (b : Perm X) := ∑ i, d (b * σ i) (σ i * b)

theorem defect_nonneg (σ : I → Perm X) (b : Perm X) : 0 ≤ defect σ b :=
  sum_nonneg fun _ _ => invariant.nonneg _ _

@[simp] theorem defect_one (σ : I → Perm X) : defect σ 1 = 0 := by
  simp only [defect,one_mul,mul_one,invariant.self,sum_const_zero]

theorem defect_mul (σ : I → Perm X) (b c : Perm X) :
    defect σ (b*c) ≤ defect σ b + defect σ c := by
  rw [defect,defect,defect,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  apply (invariant.triangle _ (b * σ i * c) _).trans
  rw [mul_assoc b c,mul_assoc b (σ i),invariant.left,
    ← mul_assoc b (σ i),← mul_assoc (σ i),invariant.right,add_comm]

@[simp] theorem defect_inv (σ : I → Perm X) (b : Perm X) :
    defect σ b⁻¹ = defect σ b := by
  apply sum_congr rfl
  intro i _
  rw [← invariant.left b (b⁻¹ * _),← mul_assoc,mul_inv_cancel,one_mul,
    ← invariant.right b (σ i),mul_assoc b _ b,mul_assoc (σ i) b⁻¹ b,inv_mul_cancel,mul_one,invariant.symm]

theorem cut_le (σ : I → Perm X) (b c : Perm X) :
    (∑ i, density (boundary (σ i) {x | b x ≠ c x})) ≤ defect σ b + defect σ c := by
  rw [defect,defect,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  apply density_union_bound
  intro x hx
  change b x ≠ c x ∧ ¬ b (σ i x) ≠ c (σ i x) at hx
  change b (σ i x) ≠ σ i (b x) ∨ c (σ i x) ≠ σ i (c x)
  by_contra! he
  exact hx.1 ((σ i).injective (he.1.symm.trans ((not_not.mp hx.2).trans he.2)))

theorem dichotomy {σ : I → Perm X} {h ε : ℝ} (hh : 0 < h) (he : Expands σ h)
    {b c : Perm X} (hb : defect σ b ≤ ε) (hc : defect σ c ≤ ε) :
    d b c ≤ 2*ε/h ∨ 1 - 2*ε/h ≤ d b c := by
  have hu : h * min (d b c) (1 - d b c) ≤ 2 * ε :=
    (he _).trans ((cut_le σ b c).trans ((add_le_add hb hc).trans_eq (two_mul ε).symm))
  have hmin : min (d b c) (1 - d b c) ≤ 2 * ε / h :=
    (le_div_iff₀ hh).mpr (by rwa [mul_comm])
  rcases min_le_iff.mp hmin with h₁|h₂
  · exact Or.inl h₁
  · exact Or.inr (by linarith)

end LinearTest.Hamming
