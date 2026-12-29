import LinearTest.TagElementary
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing

/-! # The six root groups and two signed permutations -/
noncomputable section
namespace LinearTest.Kazhdan.Upgrade
open Tag
open scoped Matrix

abbrev EL₃ (R : Type) [Ring R] := EL R (Fin 3)

variable {R : Type} [Ring R]

def rootAt {i j : Fin 3} (h : i ≠ j) (x : R) : EL₃ R :=
  ⟨root h x, root_mem h x⟩

theorem rootAt_add {i j : Fin 3} (h : i ≠ j) (x y : R) :
    rootAt h x * rootAt h y = rootAt h (x+y) := Subtype.ext (root_add h x y)

theorem rootAt_inv {i j : Fin 3} (h : i ≠ j) (x : R) :
    (rootAt h x)⁻¹ = rootAt h (-x) := Subtype.ext (Units.ext rfl)

theorem rootAt_comm {i j k l : Fin 3} (h : i ≠ j) (u : k ≠ l)
    (hj : j ≠ k) (hi : l ≠ i) (x y : R) :
    Commute (rootAt h x) (rootAt u y) := by
  apply Subtype.ext
  apply Units.ext
  change (root h x).val * (root u y).val = (root u y).val * (root h x).val
  simp [root,Matrix.mul_add,Matrix.add_mul,hj,hi,add_assoc,add_left_comm,add_comm]

theorem rootAt_bracket {i j k : Fin 3} (h : i ≠ j) (u : j ≠ k) (w : i ≠ k)
    (x y : R) :
    rootAt h x * rootAt u y * (rootAt h x)⁻¹ * (rootAt u y)⁻¹ = rootAt w (x*y) :=
  Subtype.ext (root_commutator h u w x y)

theorem rootAt_step {i j k : Fin 3} (h : i ≠ j) (u : j ≠ k) (w : i ≠ k)
    (x y : R) :
    rootAt h x * rootAt u y = rootAt w (x*y) * rootAt u y * rootAt h x :=
  mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_iff_eq_mul.mp (rootAt_bracket h u w x y))

theorem rootAt_back {i j k : Fin 3} (h : i ≠ j) (u : j ≠ k) (w : i ≠ k)
    (x y : R) :
    rootAt u y * rootAt h x = rootAt w (-(x*y)) * rootAt h x * rootAt u y := by
  rw [← rootAt_inv,mul_assoc,eq_inv_mul_iff_mul_eq]
  rw [← mul_assoc]; exact (rootAt_step h u w x y).symm

def a (x : R) := rootAt (i := 0) (j := 2) (by decide) x
def b (x : R) := rootAt (i := 1) (j := 2) (by decide) x
def c (x : R) := rootAt (i := 2) (j := 0) (by decide) x
def d (x : R) := rootAt (i := 2) (j := 1) (by decide) x
def e (x : R) := rootAt (i := 0) (j := 1) (by decide) x
def f (x : R) := rootAt (i := 1) (j := 0) (by decide) x

theorem ab (x y : R) : Commute (a x) (b y) := rootAt_comm _ _ (by decide) (by decide) _ _
theorem cd (x y : R) : Commute (c x) (d y) := rootAt_comm _ _ (by decide) (by decide) _ _
theorem ea (x y : R) : Commute (e x) (a y) := rootAt_comm _ _ (by decide) (by decide) _ _
theorem ed (x y : R) : Commute (e x) (d y) := rootAt_comm _ _ (by decide) (by decide) _ _
theorem fb (x y : R) : Commute (f x) (b y) := rootAt_comm _ _ (by decide) (by decide) _ _
theorem fc (x y : R) : Commute (f x) (c y) := rootAt_comm _ _ (by decide) (by decide) _ _
theorem eb (x y : R) : e x * b y = a (x*y) * b y * e x := rootAt_step _ _ _ _ _
theorem fa (x y : R) : f x * a y = b (x*y) * a y * f x := rootAt_step _ _ _ _ _
theorem ec (x y : R) : e x * c y = d (-(y*x)) * c y * e x := rootAt_back _ _ _ _ _
theorem fd (x y : R) : f x * d y = c (-(y*x)) * d y * f x := rootAt_back _ _ _ _ _

theorem e_word (x : R) : e x = a x * d 1 * (a x)⁻¹ * (d 1)⁻¹ := by
  unfold e a d
  rw [rootAt_bracket _ _ (by decide),mul_one]

theorem f_word (x : R) : f x = b x * c 1 * (b x)⁻¹ * (c 1)⁻¹ := by
  unfold f b c
  rw [rootAt_bracket _ _ (by decide),mul_one]

theorem d_word (x : R) : d x = c x * e 1 * (c x)⁻¹ * (e 1)⁻¹ := by
  unfold d c e
  rw [rootAt_bracket _ _ (by decide),mul_one]

def t (R : Type) [Ring R] := (a (1:R) * c (-1) * a 1)^2
def w (R : Type) [Ring R] := t R * (b 1 * d (-1) * b 1)

abbrev M (R : Type) := Matrix (Fin 3) (Fin 3) R
def mat (x : EL₃ R) := x.val.val

theorem mat_inj : Function.Injective (mat (R := R)) := fun _ _ h => Subtype.ext (Units.ext h)
theorem mat_mul (x y : EL₃ R) : mat (x*y) = mat x * mat y := rfl
theorem mat_one : mat (1:EL₃ R) = 1 := rfl

theorem special2 {α : Type} (f : Fin 2 → α) (x : α) : Matrix.vecCons x f (2:Fin 3) = f 1 := rfl
theorem two_ne_zero : (2:Fin 3) ≠ 0 := by decide
theorem two_ne_one : (2:Fin 3) ≠ 1 := by decide

local macro "computeMat" : tactic =>
  `(tactic| (ext i j; fin_cases i <;> fin_cases j <;>
    simp [special2,two_ne_zero,two_ne_zero.symm,two_ne_one,two_ne_one.symm,a,b,c,d,e,f,mat,rootAt,root,Matrix.mul_apply,Fin.sum_univ_three,
      Matrix.one_apply,Matrix.stdBasisMatrix]))

theorem t_mat : mat (t R) = !![-1,0,0;0,1,0;0,0,-1] := by
  simp only [t,pow_two,mat_mul]
  computeMat

theorem w_mat : mat (w R) = !![-1,0,0;0,0,1;0,1,0] := by
  simp only [w,mat_mul,t_mat]
  computeMat

local macro "signed" : tactic =>
  `(tactic| (apply mat_inj; simp only [mat_mul,mat_one,t_mat,w_mat]; computeMat))

theorem tt : t R * t R = 1 := by signed
theorem ww : w R * w R = 1 := by signed
theorem ta (x : R) : a x * t R = t R * a x := by signed
theorem tb (x : R) : b x * t R = t R * b (-x) := by signed
theorem tc (x : R) : c x * t R = t R * c x := by signed
theorem td (x : R) : d x * t R = t R * d (-x) := by signed
theorem te (x : R) : e x * t R = t R * e (-x) := by signed
theorem tf (x : R) : f x * t R = t R * f (-x) := by signed
theorem wa (x : R) : a x * w R = w R * e (-x) := by signed
theorem wb (x : R) : b x * w R = w R * d x := by signed
theorem wc (x : R) : c x * w R = w R * f (-x) := by signed
theorem wd (x : R) : d x * w R = w R * b x := by signed

theorem all_roots (H : Subgroup (EL₃ R)) (ha : ∀ x, a x ∈ H) (hb : ∀ x, b x ∈ H)
    (hc : ∀ x, c x ∈ H) (hd : ∀ x, d x ∈ H) : H = ⊤ := by
  have he (x : R) : e x ∈ H := by
    rw [e_word]
    exact H.mul_mem (H.mul_mem (H.mul_mem (ha x) (hd 1)) (H.inv_mem (ha x))) (H.inv_mem (hd 1))
  have hf (x : R) : f x ∈ H := by
    rw [f_word]
    exact H.mul_mem (H.mul_mem (H.mul_mem (hb x) (hc 1)) (H.inv_mem (hb x))) (H.inv_mem (hc 1))
  let L := H.map (EL R (Fin 3)).subtype
  have hL : EL R (Fin 3) ≤ L := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i,j,h,x,rfl⟩
    refine ⟨rootAt h x,?_,rfl⟩
    fin_cases i <;> fin_cases j <;> first
      | exact False.elim (h rfl)
      | exact ha x | exact hb x | exact hc x | exact hd x | exact he x | exact hf x
  apply H.eq_top_iff'.mpr
  intro g
  obtain ⟨g',hg',heq⟩ := hL g.property
  exact (Subtype.ext heq : g' = g) ▸ hg'

end LinearTest.Kazhdan.Upgrade
