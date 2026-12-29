import LinearTest.SmoothLevi
import LinearTest.TagElementary
/-! # P K.5 for tag blocks over an arbitrary associative ring

The two shear identities work on opposite sides. Each uses a unit
coordinate, so the order of multiplication is immaterial only there.
No commutativity of the coefficient ring is used.
-/
noncomputable section
namespace LinearTest.Levi.TagPart
open Tag Tag.Block Finset
open Matrix (single_one_vecMul mulVec_single_one one_apply stdBasisMatrix)
open scoped Matrix
variable {R D : Type} [Ring R] [Fintype D] [DecidableEq D]

def diagonalJ (u : (Matrix D D R)ˣ) : Block R D := ⟨0,u,0,0⟩

def liftJ : EL R D →* J R D where
  toFun u := ⟨diagonalJ u.val,u.property⟩
  map_one' := rfl
  map_mul' u v := by
    apply Subtype.ext
    change diagonalJ (u.val*v.val) = diagonalJ u.val * diagonalJ v.val
    simp [product,diagonalJ]

theorem root_row {i j : D} (h : i ≠ j) (c : R) :
    row (Pi.single i (1:R)) * diagonalJ (root h c) =
      diagonalJ (root h c) * row (Pi.single i (1:R)) * row (Pi.single j c) := by
  have e : Pi.single i (1:R) ᵥ* (root h c).val = Pi.single j c + Pi.single i (1:R) := by
    rw [single_one_vecMul]
    funext k
    by_cases hk : j = k <;> by_cases hi : i = k <;>
      simp [root,one_apply,Pi.single_apply,hk,hi,h,h.symm,stdBasisMatrix,eq_comm,add_comm]
  simp only [product,diagonalJ,row,e]
  simp

theorem root_col {i j : D} (h : i ≠ j) (c : R) :
    diagonalJ (root h c) * col (Pi.single j (1:R)) =
      col (Pi.single i c) * (col (Pi.single j (1:R)) * diagonalJ (root h c)) := by
  have e : (root h c).val *ᵥ Pi.single j (1:R) = Pi.single i c + Pi.single j (1:R) := by
    rw [mulVec_single_one]
    funext k
    by_cases hk : j = k <;> by_cases hi : i = k <;>
      simp [root,one_apply,Pi.single_apply,hk,hi,h,h.symm,stdBasisMatrix,eq_comm,add_comm]
  simp only [product,diagonalJ,col,e]
  simp
  funext k
  simp [Pi.single_apply,Matrix.one_apply,eq_comm]

theorem split_row (x y : D → R) : row (x+y) = row x * row y := by
  simp [row,product,add_comm]

theorem split_col (x y : D → R) : col (x+y) = col x * col y := by
  simp [col,product]

theorem single_sum (x : D → R) : ∑ i, Pi.single i (x i) = x := by
  funext j
  simp [sum_apply,Pi.single_apply]

theorem decompose (g : Block R D) :
    g = col g.b * diagonalJ g.s * row g.a * center g.z := by
  simp [product,col,row,diagonalJ,center]

variable [Nontrivial D]

theorem generate_units (S : Subgroup (ℕ → Block R D))
    (hr : ∀ i, (fun _ => row (Pi.single i (1:R))) ∈ S)
    (hc : ∀ i, (fun _ => col (Pi.single i (1:R))) ∈ S)
    (hl : ∀ l : ℕ → EL R D, (fun n => diagonalJ (l n).val) ∈ S)
    (g : ℕ → J R D) : (fun n => (g n).val) ∈ S := by
  have hallR (x : ℕ → D → R) : (fun n => row (x n)) ∈ S := by
    have hm (j : D) : (fun n => row (Pi.single j (x n j))) ∈ S := by
      obtain ⟨i,hij⟩ := exists_ne j
      exact difference S (hr i)
        (hl fun n => ⟨_,root_mem hij (x n j)⟩) (fun n => root_row hij (x n j))
    simpa only [single_sum] using sum_mem S row rfl split_row univ
      (fun n j => Pi.single j (x n j)) hm
  have hallC (x : ℕ → D → R) : (fun n => col (x n)) ∈ S := by
    have hm (i : D) : (fun n => col (Pi.single i (x n i))) ∈ S := by
      obtain ⟨j,hji⟩ := exists_ne i
      exact difference' S (hl fun n => ⟨_,root_mem hji.symm (x n i)⟩)
        (hc j) (fun n => root_col hji.symm (x n i))
    simpa only [single_sum] using sum_mem S col rfl split_col univ
      (fun n j => Pi.single j (x n j)) hm
  have hallZ (z : ℕ → R) : (fun n => center (z n)) ∈ S := by
    let i : D := Classical.arbitrary D
    let u := fun _ : ℕ => row (Pi.single i (1:R))
    let v := fun n : ℕ => col (Pi.single i (z n))
    have hu : u ∈ S := hallR _
    have hv : v ∈ S := hallC _
    have he : u * v * u⁻¹ * v⁻¹ = fun n => center (z n) :=
      funext fun n => center_commutator i (z n)
    rw [←he]
    exact S.mul_mem (S.mul_mem (S.mul_mem hu hv) (S.inv_mem hu)) (S.inv_mem hv)
  have hg : (fun n => (g n).val) = (fun n => col (g n).val.b) *
      (fun n => diagonalJ (g n).val.s) * (fun n => row (g n).val.a) *
      (fun n => center (g n).val.z) := funext fun n => decompose _
  rw [hg]
  exact S.mul_mem (S.mul_mem (S.mul_mem (hallC _)
    (hl fun n => ⟨_,(g n).property⟩)) (hallR _)) (hallZ _)

theorem generate (S : Subgroup (ℕ → Block R D))
    (hc : ∀ g : J R D, (fun _ => g.val) ∈ S)
    (hl : ∀ l : ℕ → EL R D, (fun n => diagonalJ (l n).val) ∈ S)
    (g : ℕ → J R D) : (fun n => (g n).val) ∈ S :=
  generate_units S (fun _ => hc ⟨_,row_mem _⟩) (fun _ => hc ⟨_,col_mem _⟩) hl g

theorem tag (h : RelativeT.Property (EL R D) ⊤) :
    RelativeT.Property (J R D) ⊤ :=
  criterion (J R D).subtype Subtype.val_injective liftJ h generate

end LinearTest.Levi.TagPart
