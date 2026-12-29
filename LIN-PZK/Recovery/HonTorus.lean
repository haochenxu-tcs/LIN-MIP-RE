import Recovery.HonMatrix

/-! # Expressing each diagonal bit as an elementary word

The first commutator produces a transvection *within* a two-by-two
diagonal block. A torus product inside each of the three blocks then
realizes the six-copy involution, without a determinant assumption on
the coefficient ring.
-/
noncomputable section
namespace LinearTest.Hon.Torus
open BitGame Matrix
open scoped Classical Matrix

variable {R : Type} [Ring R]

theorem corner (i j : Three) (hij : i ≠ j) (x y : R) (hyx : y*x = 0) :
    ∃ u, u ∈ Tag.EL R Three ∧ u.val = 1 + stdBasisMatrix i i (x*y) := by
  let a := Tag.root hij x
  let b := Tag.root hij.symm y
  refine ⟨a*b*a⁻¹*b⁻¹,?_,?_⟩
  · have ha : a ∈ Tag.EL R Three := Tag.root_mem _ _
    have hb : b ∈ Tag.EL R Three := Tag.root_mem _ _
    exact mul_mem (mul_mem (mul_mem ha hb) (inv_mem ha)) (inv_mem hb)
  · have he : a.val * b.val = (1 + stdBasisMatrix i i (x*y)) * b.val * a.val := by
      change (1 + stdBasisMatrix i j x) * (1 + stdBasisMatrix j i y) =
        (1 + stdBasisMatrix i i (x*y)) * (1 + stdBasisMatrix j i y) *
          (1 + stdBasisMatrix i j x)
      simp only [Matrix.add_mul,Matrix.mul_add,one_mul,mul_one,
        StdBasisMatrix.mul_same,
        StdBasisMatrix.mul_of_ne _ _ _ _ hij,zero_mul,
        mul_assoc,hyx,mul_zero,stdBasisMatrix_zero]
      abel
    change a.val*b.val*(a⁻¹).val*(b⁻¹).val = _
    rw [he,mul_assoc _ a.val,Units.mul_inv,mul_one,mul_assoc,Units.mul_inv,mul_one]

def insert (i : Three) (a : Matrix Two Two R) :=
  (1 : Matrix Three Three (Matrix Two Two R)) + stdBasisMatrix i i (a - 1)

theorem insert_mul (i : Three) (a b : Matrix Two Two R) :
    insert i (a*b) = insert i a * insert i b := by
  unfold insert
  rw [Matrix.add_mul,one_mul,Matrix.mul_add,mul_one,
    StdBasisMatrix.mul_same]
  have he : a*b - 1 = (b-1) + ((a-1) + (a-1)*(b-1)) := by
    simp only [sub_mul,mul_sub,one_mul,mul_one]
    abel
  rw [he,stdBasisMatrix_add,stdBasisMatrix_add]
  abel

theorem insert_root (i : Three) (a b : Two) (hab : a ≠ b) (x : R) :
    ∃ u, u ∈ Tag.EL (Matrix Two Two R) Three ∧
      u.val = insert i (1 + stdBasisMatrix a b x) := by
  obtain ⟨u,hu,he⟩ := corner i _ (next_ne i) (stdBasisMatrix a a x)
    (stdBasisMatrix a b 1) (by simp [hab.symm])
  refine ⟨u,hu,?_⟩
  simpa [insert] using he

def turn (x : R) : Matrix Two Two R :=
  (1 + stdBasisMatrix 0 1 x) * (1 + stdBasisMatrix 1 0 (-x)) * (1 + stdBasisMatrix 0 1 x)

theorem turn_eq (x : R) (hx : x*x = 1) : turn x * turn (-1) = Matrix.scalar Two x := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [turn,Matrix.mul_apply,Fin.sum_univ_two,Matrix.scalar,Matrix.diagonal,
      Matrix.one_apply,stdBasisMatrix,hx]

theorem insert_turn (i : Three) (x : R) :
    ∃ u, u ∈ Tag.EL (Matrix Two Two R) Three ∧ u.val = insert i (turn x) := by
  obtain ⟨a,ha,he⟩ := insert_root i 0 1 (by decide) x
  obtain ⟨b,hb,hf⟩ := insert_root i 1 0 (by decide) (-x)
  exact ⟨a*b*a,mul_mem (mul_mem ha hb) ha,by rw [Units.val_mul,Units.val_mul,he,hf,
    ← insert_mul,← insert_mul,turn]⟩

theorem insert_bit (i : Three) (x : R) (hx : x*x = 1) :
    ∃ u, u ∈ Tag.EL (Matrix Two Two R) Three ∧
      u.val = insert i (Matrix.scalar Two x) := by
  obtain ⟨a,ha,he⟩ := insert_turn i x
  obtain ⟨b,hb,hf⟩ := insert_turn i (-1 : R)
  exact ⟨a*b,mul_mem ha hb,by rw [Units.val_mul,he,hf,← insert_mul,turn_eq x hx]⟩

theorem triple (x : Matrix Two Two R) :
    insert 0 x * insert 1 x * insert 2 x = Matrix.scalar Three x := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    simp [insert,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply,
      Matrix.scalar,Matrix.diagonal,stdBasisMatrix]

theorem scalar_mem (x : R) (hx : x*x = 1) :
    ∃ u, u ∈ Tag.EL (Matrix Two Two R) Three ∧
      u.val = Matrix.scalar Three (Matrix.scalar Two x) := by
  obtain ⟨a,ha,he⟩ := insert_bit 0 x hx
  obtain ⟨b,hb,hf⟩ := insert_bit 1 x hx
  obtain ⟨c,hc,hg⟩ := insert_bit 2 x hx
  exact ⟨a*b*c,mul_mem (mul_mem ha hb) hc,
    by rw [Units.val_mul,Units.val_mul,he,hf,hg,triple]⟩

end LinearTest.Hon.Torus
