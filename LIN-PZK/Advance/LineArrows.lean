import Advance.LineClass

/-! # Row and column identities for every family member -/
noncomputable section
namespace LinearTest.Path
open Matrix Finset Equiv Center PanelRepair
open scoped Matrix Classical BigOperators
attribute [local instance] Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 4096

variable {I Z : Type} [Fintype I] [Fintype Z]
    {X Y : I → Type} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    {e : ∀ i, X i ↪ Z} {f : ∀ i, Y i ↪ Z}

variable {A : I → Type} [∀ i, Group (A i)] [∀ i, Fintype (A i)]
    [DecidableEq Z] {P : ∀ i, Free (A i) (X i)} {M : Matrix Z Z ℂ}

theorem all_rows (e : ∀ i, X i ↪ Z) {D : Type} [Fintype D] {M N : Matrix Z D ℂ}
    (h : ∀ i, (pointColumns (e i))ᴴ * M = (pointColumns (e i))ᴴ * N)
    (hh : ∀ x ∈ Halo.missing e, ∀ y, M x y = N x y) : M = N := by
  ext x y
  by_cases hx : x ∈ Halo.missing e
  · exact hh x hx y
  · change ¬∀ i, x ∉ Set.range (e i) at hx
    push_neg at hx
    obtain ⟨i,z,rfl⟩ := hx
    have he := congrArg (fun T => T z y) (h i)
    dsimp only at he
    rw [pointColumns_row,pointColumns_row] at he
    exact he

theorem InShifts.column (he : Halo.Separate e) (h : InShifts e P M)
    (i : I) {D : Matrix (X i) (X i) ℂ}
    (hi : (pointColumns (e i))ᴴ * M = D * (pointColumns (e i))ᴴ) :
    M * pointColumns (e i) = pointColumns (e i) * D := by
  refine all_rows e (fun j => ?_) ?_
  · rw [← Matrix.mul_assoc,← Matrix.mul_assoc]
    by_cases hij : i = j
    · subst j
      rw [hi,Matrix.mul_assoc,pointColumns_isometry (e i).injective,Matrix.mul_one,Matrix.one_mul]
    obtain ⟨c,hc⟩ := h.1 j
    rw [hc,Matrix.mul_assoc,pointColumns_orthogonal (he j i (Ne.symm hij)),Matrix.mul_zero,Matrix.zero_mul]
  · intro x hx y
    obtain ⟨s,hs⟩ := h.2
    have hn (u : X i) : x ≠ e i u := fun he => hx i ⟨u,he.symm⟩
    simp [Matrix.mul_apply,hs _ hx,pointColumns,ite_mul,hn]

theorem InShifts.halo (h : InShifts e P M) {s : ℂ}
    (hs : ∀ x ∈ Halo.missing e, ∀ y, M x y = if x = y then s else 0)
    (x : Z) (hx : x ∈ Halo.missing e) (y : Z) :
    M y x = if y = x then s else 0 := by
  by_cases hy : y ∈ Halo.missing e
  · exact hs y hy x
  change ¬∀ i, y ∉ Set.range (e i) at hy
  push_neg at hy
  obtain ⟨i,z,rfl⟩ := hy
  obtain ⟨c,hc⟩ := h.1 i
  have he := congrArg (fun T => T z x) hc
  dsimp only at he
  rw [pointColumns_row] at he
  have hn (u : X i) : x ≠ e i u := fun h => hx i ⟨u,h.symm⟩
  rw [if_neg (hn z).symm,he,Matrix.mul_apply]
  simp [pointColumns,hn]

end LinearTest.Path
