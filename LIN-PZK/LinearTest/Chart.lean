import LinearTest.SumTest
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# Exact chart realization

Primary Proposition D.2(i). Right multiplication of integral block matrices
induces an action on their top rows modulo M. These pairs of residue rows
suffice for the point set. All queries share the same last row coordinate.
-/

namespace LinearTest.Chart

open Matrix
open scoped Matrix

variable {d r s M : ℕ}

/-- Integral upper triangular blocks with diagonal 1, S, I. -/
@[ext] structure Block (d r : ℕ) where
  A : Fin d → ℤ
  S : Matrix.SpecialLinearGroup (Fin d) ℤ
  B : Matrix (Fin d) (Fin r) ℤ
  Z : Fin r → ℤ

def blockMul (g h : Block d r) : Block d r :=
  ⟨h.A + g.A ᵥ* h.S.val, g.S * h.S, g.B + g.S.val * h.B,
    g.Z + h.Z + g.A ᵥ* h.B⟩

def blockOne : Block d r := ⟨0, 1, 0, 0⟩

def blockInv (g : Block d r) : Block d r :=
  ⟨-(g.A ᵥ* (g.S⁻¹).val), g.S⁻¹, -((g.S⁻¹).val * g.B),
    -g.Z + (g.A ᵥ* (g.S⁻¹).val) ᵥ* g.B⟩

instance : Group (Block d r) where
  mul := blockMul
  one := blockOne
  inv := blockInv
  mul_assoc g h k := by
    change blockMul (blockMul g h) k = blockMul g (blockMul h k)
    apply Block.ext <;>
      simp only [blockMul, SpecialLinearGroup.coe_mul, add_vecMul, vecMul_add,
        vecMul_vecMul, Matrix.mul_add, Matrix.mul_assoc, mul_assoc] <;> abel
  one_mul g := by
    change blockMul blockOne g = g
    apply Block.ext <;> simp [blockOne, blockMul]
  mul_one g := by
    change blockMul g blockOne = g
    apply Block.ext <;> simp [blockOne, blockMul]
  inv_mul_cancel g := by
    change blockMul (blockInv g) g = blockOne
    apply Block.ext <;>
      simp only [blockMul, blockInv, blockOne, neg_vecMul, vecMul_vecMul,
        ← SpecialLinearGroup.coe_mul, inv_mul_cancel, SpecialLinearGroup.coe_one, vecMul_one]
      <;> abel

/-- The central translation by an integral offset. -/
def translation (d : ℕ) (t : Fin r → ℤ) : Block d r := ⟨0,1,0,t⟩

theorem central (g : Block d r) (t : Fin r → ℤ) :
    g * translation d t = translation d t * g := by
  change blockMul _ _ = blockMul _ _
  apply Block.ext <;> simp [blockMul, translation, add_comm]

abbrev Point (d r M : ℕ) := (Fin d → ZMod M) × (Fin r → ZMod M)

def red (M : ℕ) (x : Fin r → ℤ) : Fin r → ZMod M :=
  Int.castRingHom (ZMod M) ∘ x

def redMat (M : ℕ) (v : Matrix (Fin r) (Fin s) ℤ) :=
  v.map (Int.castRingHom (ZMod M))

theorem red_add (x y : Fin r → ℤ) :
    red M (x + y) = red M x + red M y := by
  funext i
  simp [red]

theorem red_vec (x : Fin r → ℤ) (v : Matrix (Fin r) (Fin s) ℤ) :
    red M (x ᵥ* v) = red M x ᵥ* redMat M v := by
  funext i
  exact (Int.castRingHom (ZMod M)).map_vecMul v x i

theorem red_mul (v : Matrix (Fin d) (Fin r) ℤ) (w : Matrix (Fin r) (Fin s) ℤ) :
    redMat M (v * w) = redMat M v * redMat M w := Matrix.map_mul

theorem redMat_add (v w : Matrix (Fin r) (Fin s) ℤ) :
    redMat M (v + w) = redMat M v + redMat M w := by
  ext
  simp [redMat]

@[simp] theorem red_zero : red M (0 : Fin r → ℤ) = 0 := by
  funext i
  simp [red]

@[simp] theorem redMat_zero :
    redMat M (0 : Matrix (Fin r) (Fin s) ℤ) = 0 := by
  ext
  simp [redMat]

@[simp] theorem redMat_one :
    redMat M (1 : Matrix (Fin r) (Fin r) ℤ) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [redMat, Matrix.one_apply, h]

/-- Right multiplication on the two nonconstant blocks of the first row. -/
def act (x : Point d r M) (g : Block d r) : Point d r M :=
  (red M g.A + x.1 ᵥ* redMat M g.S.val, x.2 + red M g.Z + x.1 ᵥ* redMat M g.B)

theorem act_mul (x : Point d r M) (g h : Block d r) :
    act (act x g) h = act x (g * h) := by
  change act (act x g) h = act x (blockMul g h)
  apply Prod.ext <;>
    simp only [act, blockMul, SpecialLinearGroup.coe_mul, red_add, red_vec, red_mul,
      redMat_add, add_vecMul, vecMul_add, vecMul_vecMul] <;> abel

@[simp] theorem act_one (x : Point d r M) : act x 1 = x := by
  change act x blockOne = x
  simp [act, blockOne]

def perm (g : Block d r) : Equiv.Perm (Point d r M) where
  toFun x := act x g
  invFun x := act x g⁻¹
  left_inv x := by simp only [act_mul, mul_inv_cancel, act_one]
  right_inv x := by simp only [act_mul, inv_mul_cancel, act_one]

theorem act_translation (x : Point d r M) (t : Fin r → ℤ) :
    act x (translation d t) = (x.1, x.2 + red M t) := by
  simp [act, translation]

/-- The stabilizer from D.2, written as two matrix kernel conditions. -/
def stabilizer (d : ℕ) (v : Matrix (Fin r) (Fin s) ℤ) : Subgroup (Block d r) where
  carrier := {g | g.Z ᵥ* v = 0 ∧ g.B * v = 0}
  one_mem' := by
    change blockOne.Z ᵥ* v = 0 ∧ (blockOne : Block d r).B * v = 0
    simp [blockOne]
  mul_mem' := by
    intro g h hg hh
    obtain ⟨hz,hb⟩ := hg
    obtain ⟨hz',hb'⟩ := hh
    change (blockMul g h).Z ᵥ* v = 0 ∧ (blockMul g h).B * v = 0
    simp [blockMul, add_vecMul, vecMul_vecMul, Matrix.add_mul, Matrix.mul_assoc, hz, hb, hz', hb']
  inv_mem' := by
    intro g hg
    obtain ⟨hz,hb⟩ := hg
    change (blockInv g).Z ᵥ* v = 0 ∧ (blockInv g).B * v = 0
    simp [blockInv, add_vecMul, neg_vecMul, vecMul_vecMul, Matrix.neg_mul, Matrix.mul_assoc, hz, hb]

theorem mem_stabilizer (v : Matrix (Fin r) (Fin s) ℤ) (g : Block d r) :
    g ∈ stabilizer d v ↔ g.Z ᵥ* v = 0 ∧ ∀ i, (g.B i) ᵥ* v = 0 := by
  change g.Z ᵥ* v = 0 ∧ g.B * v = 0 ↔ _
  apply and_congr_right
  intro _
  constructor
  · intro h i
    rw [← Matrix.mul_apply_eq_vecMul, h]
    rfl
  · intro h
    ext i j
    exact congrFun (h i) j

variable {L : Type*}

/-- A chart is encoded by its integral matrix acting on row vectors. The
argument only needs linearity, hence also covers every split chart. -/
def color (v : Matrix (Fin r) (Fin s) ℤ) (f : (Fin s → ZMod M) → L)
    (x : Point d r M) : L := f (x.2 ᵥ* redMat M v)

theorem invariant (v : Matrix (Fin r) (Fin s) ℤ) (f : (Fin s → ZMod M) → L)
    (x : Point d r M) {g : Block d r} (hg : g ∈ stabilizer d v) :
    color v f (act x g) = color v f x := by
  change g.Z ᵥ* v = 0 ∧ g.B * v = 0 at hg
  simp only [color, act, add_vecMul, vecMul_vecMul, ← red_vec, ← red_mul, hg.1, hg.2,
    red_zero, redMat_zero, vecMul_zero, add_zero]

theorem offset (v : Matrix (Fin r) (Fin s) ℤ) (f : (Fin s → ZMod M) → L)
    (x : Point d r M) (t : Fin r → ℤ) :
    color v f (act x (translation d t)) = f ((x.2 + red M t) ᵥ* redMat M v) := by
  rw [act_translation]
  rfl

/-- Uniform point measure projects to uniform residue measure. -/
theorem uniform [NeZero M] (d : ℕ) (T : (Fin r → ZMod M) → Prop) :
    failures (fun x : Point d r M => T x.2) =
      Fintype.card (Fin d → ZMod M) * failures T := by
  rw [failures_prod]
  simp [Nat.nsmul_eq_mul]

/-- Exact failure counts for any predicate on the whole family of offset
readings. In particular, a test may read any finite list with repetitions,
over chart widths that vary by color, including width zero. -/
theorem realization [NeZero M] {ι : Type*} (d : ℕ) (width : ι → ℕ)
    (v : ∀ i, Matrix (Fin r) (Fin (width i)) ℤ)
    (f : ∀ i, (Fin (width i) → ZMod M) → L)
    (T : (ι → (Fin r → ℤ) → L) → Prop) :
    (∀ (i : ι) (x : Point d r M) (g : Block d r), g ∈ stabilizer d (v i) →
      color (v i) (f i) (act x g) = color (v i) (f i) x) ∧
    failures (fun x : Point d r M =>
      T (fun i t => color (v i) (f i) (act x (translation d t)))) =
      Fintype.card (Fin d → ZMod M) * failures (fun z : Fin r → ZMod M =>
        T (fun i t => f i ((z + red M t) ᵥ* redMat M (v i)))) := by
  refine ⟨fun i x g hg => invariant (v i) (f i) x hg, ?_⟩
  simp_rw [offset]
  exact uniform d (fun z : Fin r → ZMod M =>
    T (fun i t => f i ((z + red M t) ᵥ* redMat M (v i))))

end LinearTest.Chart
