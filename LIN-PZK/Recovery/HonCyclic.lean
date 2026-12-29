import Recovery.HonGeneration

/-! # An explicit generating space for the first root -/
noncomputable section
namespace LinearTest.Hon.Generate
open Draw Test Words BitGame SemidirectProduct ChartsRecovery
open Matrix
open scoped Classical Matrix BigOperators

section
variable {I R : Type} [Ring R] (v : I → R)

abbrev Directions (I : Type) := Two × Two × Option I

def basis : Directions I → Matrix Two Two R
  | (i,j,none) => stdBasisMatrix i j 1
  | (i,j,some a) => stdBasisMatrix i j (v a)

def coefficients (S : Subring (Matrix Two Two R))
    (h : ∀ i j, stdBasisMatrix i j (1 : R) ∈ S) : Subring R where
  carrier := {x | ∀ i j, stdBasisMatrix i j x ∈ S}
  one_mem' := h
  zero_mem' := by intro i j; rw [stdBasisMatrix_zero]; exact S.zero_mem
  add_mem' {x y} hx hy i j := by
    rw [stdBasisMatrix_add]
    exact S.add_mem (hx i j) (hy i j)
  neg_mem' {x} hx i j := by
    rw [show stdBasisMatrix i j (-x) = -stdBasisMatrix i j x from
      map_neg (stdBasisMatrixAddMonoidHom i j) x]
    exact S.neg_mem (hx i j)
  mul_mem' {x y} hx hy i j := by
    simpa using S.mul_mem (hx i 0) (hy 0 j)

theorem basis_generates (hv : Subring.closure (Set.range v) = ⊤) :
    Subring.closure (Set.range (basis v)) = ⊤ := by
  let S := Subring.closure (Set.range (basis v))
  have h (i j : Two) : stdBasisMatrix i j (1 : R) ∈ S :=
    Subring.subset_closure ⟨(i,j,none),rfl⟩
  have hh : Subring.closure (Set.range v) ≤ coefficients S h := by
    apply Subring.closure_le.mpr
    rintro _ ⟨a,rfl⟩ i j
    exact Subring.subset_closure ⟨(i,j,some a),rfl⟩
  rw [hv] at hh
  apply top_unique
  intro x _
  have he : (∑ i, ∑ j, stdBasisMatrix i j (x i j)) = x :=
    (matrix_eq_sum_stdBasisMatrix x).symm
  rw [← he]
  apply S.sum_mem
  intro i _
  apply S.sum_mem
  intro j _
  have hx : x i j ∈ coefficients S h := hh (Subring.mem_top _)
  exact hx i j

theorem propagate (S : Subgroup (Matrix Three Three R)ˣ)
    (hu : Tag.root (by decide : (1:Three) ≠ 2) (1:R) ∈ S)
    (hv : Tag.root (by decide : (2:Three) ≠ 0) (1:R) ∈ S) (a : R)
    (ha : Tag.root (by decide : (0:Three) ≠ 1) a ∈ S) {i j : Three} (h : i ≠ j) :
    Tag.root h a ∈ S := by
  have step {i j k : Three} {x y : R} {h₁ : i ≠ j} {h₂ : j ≠ k} (h₃ : i ≠ k)
      (hx : Tag.root h₁ x ∈ S) (hy : Tag.root h₂ y ∈ S) : Tag.root h₃ (x*y) ∈ S := by
    rw [← Tag.root_commutator h₁ h₂ h₃]
    exact S.mul_mem (S.mul_mem (S.mul_mem hx hy) (S.inv_mem hx)) (S.inv_mem hy)
  have h02 : Tag.root (by decide : (0:Three) ≠ 2) a ∈ S :=
    by simpa using step (by decide) ha hu
  have h10u : Tag.root (by decide : (1:Three) ≠ 0) (1:R) ∈ S :=
    by simpa using step (by decide) hu hv
  have h21 : Tag.root (by decide : (2:Three) ≠ 1) a ∈ S :=
    by simpa using step (by decide) hv ha
  have h12 : Tag.root (by decide : (1:Three) ≠ 2) a ∈ S :=
    by simpa using step (by decide) h10u h02
  have h20 : Tag.root (by decide : (2:Three) ≠ 0) a ∈ S :=
    by simpa using step (by decide) h21 h10u
  have h10 : Tag.root (by decide : (1:Three) ≠ 0) a ∈ S :=
    by simpa using step (by decide) h12 hv
  fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | assumption

theorem cyclic (hv : Subring.closure (Set.range v) = ⊤)
    (S : Subgroup (Matrix Three Three R)ˣ)
    (h₀ : Tag.root (by decide : (0:Three) ≠ 1) (1:R) ∈ S)
    (h₁ : Tag.root (by decide : (1:Three) ≠ 2) (1:R) ∈ S)
    (h₂ : Tag.root (by decide : (2:Three) ≠ 0) (1:R) ∈ S)
    (hg : ∀ j, Tag.root (by decide : (0:Three) ≠ 1) (v j) ∈ S) :
    Tag.EL R Three ≤ S :=
  Levi.TagPart.elementary (by decide) v hv S
    (fun h => propagate S h₁ h₂ 1 h₀ h) (fun h j => propagate S h₁ h₂ _ (hg j) h)

end

abbrev Body (r p : ℕ) (J : Type) := Matrix Two Two (MonoidAlgebra (ZMod p) (T r J))
abbrev Names (r : ℕ) (J : Type) := Option (Directions (TagKey r J ⊕ TagKey r J))
abbrev Space (r p : ℕ) (J : Type) := Names r J → ZMod p

variable (r p : ℕ) [Fact p.Prime] (J : Type) [Fintype J]

def generators : Names r J → Body r p J
  | none => 1
  | some j => basis (ringGen p (alphabet r J)) j

theorem generators_closure : Subring.closure (Set.range (generators r p J)) = ⊤ := by
  apply top_unique
  rw [← basis_generates _ (ringGen_closure p _ (all_tags r J))]
  apply Subring.closure_mono
  rintro _ ⟨j,rfl⟩
  exact ⟨some j,rfl⟩

def coeffMap : Space r p J →ₗ[ZMod p] Body r p J where
  toFun a := ∑ j, a j • generators r p J j
  map_add' := by intro x y; simp [add_smul,Finset.sum_add_distrib]
  map_smul' := by intro c x; simp [smul_smul,Finset.smul_sum]

theorem direction (j : Names r J) : coeffMap r p J (Pi.single j 1) = generators r p J j := by
  change (∑ u, (Pi.single j (1 : ZMod p) : Space r p J) u • generators r p J u) = _
  rw [Finset.sum_eq_single j]
  · simp
  · intro u _ hu
    simp [Pi.single_apply,hu]
  · simp

def letter (z : Three × Space r p J) : (Matrix Three Three (Body r p J))ˣ :=
  Tag.root (next_ne z.1) (if z.1 = 0 then coeffMap r p J z.2 else z.2 none • 1)

theorem generates : Subgroup.closure (Set.range (letter r p J)) = Tag.EL (Body r p J) Three := by
  apply le_antisymm
  · apply (Subgroup.closure_le _).mpr
    rintro _ ⟨a,rfl⟩
    exact Tag.root_mem _ _
  · let S := Subgroup.closure (Set.range (letter r p J))
    have hx (j : Names r J) :
        Tag.root (by decide : (0:Three) ≠ 1) (generators r p J j) ∈ S := by
      refine Subgroup.subset_closure ⟨(0,Pi.single j 1),?_⟩
      simp [letter,direction]
    apply cyclic _ (generators_closure r p J) S (hx none) _ _ hx
    · refine Subgroup.subset_closure ⟨(1,1),?_⟩
      simp [letter]
    · refine Subgroup.subset_closure ⟨(2,1),?_⟩
      simp [letter]

end LinearTest.Hon.Generate
