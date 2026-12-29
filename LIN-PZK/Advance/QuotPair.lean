import Advance.QuotFinite
import Recovery.HonHeisenberg

/-!
The three pair groups as subgroups of the actual outer elementary group.
Only the displayed elementary matrices occur. No ambient-group relations
beyond ordinary matrix multiplication are used.
-/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 450000
namespace LinearTest.Hon.FiniteImage
open BitGame Panel Matrix
open scoped Classical
variable {R V : Type} [Ring R]
abbrev EL (R : Type) [Ring R] := ↥(Tag.EL R Three)

def root {i j : Three} (h : i ≠ j) (a : R) : EL R :=
  ⟨Tag.root h a, Tag.root_mem h a⟩

theorem root_zero {i j : Three} (h : i ≠ j) : root h (0 : R) = 1 := by
  apply Subtype.ext
  apply Units.ext
  change 1 + stdBasisMatrix i j (0 : R) = 1
  simp

theorem commutator {i j k : Three} (h : i ≠ j) (e : j ≠ k) (d : i ≠ k) (a b : R) :
    bracket (root h a) (root e b) = root d (a*b) :=
  Subtype.ext (Tag.root_commutator h e d a b)

def tri (i : Three) (a b c : R) : EL R :=
  root (next_ne (BitGame.next i)) b * root (next_ne i) a * root (Panel.distinct i) c

theorem tri_val (i : Three) (a b c : R) :
    (tri i a b c).val.val = 1 + stdBasisMatrix i (BitGame.next i) a +
      stdBasisMatrix (BitGame.next i) (BitGame.next (BitGame.next i)) b +
      stdBasisMatrix i (BitGame.next (BitGame.next i)) c := by
  simp [tri,root,Tag.root,Matrix.add_mul,Matrix.mul_add,
    (Panel.distinct i).symm,(next_ne i).symm]
  abel

theorem tri_mul (i : Three) (a b c d e f : R) :
    tri i a b c * tri i d e f = tri i (a+d) (b+e) (c+f+a*e) := by
  apply Subtype.ext
  apply Units.ext
  change (tri i a b c).val.val * (tri i d e f).val.val = _
  rw [tri_val,tri_val,tri_val]
  simp [Matrix.add_mul,Matrix.mul_add,(Panel.distinct i).symm,(next_ne i).symm,
    (next_ne (BitGame.next i)).symm,stdBasisMatrix_add]
  abel

theorem tri_inj (i : Three) {a b c d e f : R} (h : tri i a b c = tri i d e f) :
    a = d ∧ b = e ∧ c = f := by
  have eq := congrArg (fun t : EL R => t.val.val) h
  change (tri i a b c).val.val = (tri i d e f).val.val at eq
  rw [tri_val,tri_val] at eq
  have s (j k : Three) := congrFun (congrFun eq j) k
  let j := BitGame.next i
  let k := BitGame.next j
  simpa [j,k,stdBasisMatrix,Matrix.one_apply,next_ne i,(next_ne i).symm,
    next_ne (BitGame.next i),(next_ne (BitGame.next i)).symm,Panel.distinct i]
    using And.intro (s i j) (And.intro (s j k) (s i k))

variable {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) R]
    [AddCommGroup V] [Module (ZMod p) V]

/-- The vector root precedes the scalar root in the cyclic order. -/
def forward (i : Three) (L : V →ₗ[ZMod p] R) : Pair p V →* EL R where
  toFun g := tri i (L g.x) (g.y • 1) (L (g.y • g.x - g.z))
  map_one' := by
    change tri i (L 0) ((0 : ZMod p) • 1) (L ((0 : ZMod p) • (0 : V) - 0)) = 1
    simp [tri,root_zero]
  map_mul' g h := by
    change tri i (L (g.x+h.x)) ((g.y+h.y) • 1)
      (L ((g.y+h.y) • (g.x+h.x) - (g.z+h.z+g.y • h.x))) = _
    rw [tri_mul]
    simp only [map_add,map_sub,map_smul,add_smul,smul_add,mul_smul_comm,mul_one]
    abel

/-- The scalar root precedes the vector root in the cyclic order. -/
def backward (i : Three) (L : V →ₗ[ZMod p] R) : Pair p V →* EL R where
  toFun g := tri i (g.y • 1) (L g.x) (L g.z)
  map_one' := by
    change tri i ((0 : ZMod p) • 1) (L 0) (L 0) = 1
    simp [tri,root_zero]
  map_mul' g h := by
    change tri i ((g.y+h.y) • 1) (L (g.x+h.x)) (L (g.z+h.z+g.y • h.x)) = _
    rw [tri_mul]
    simp only [map_add,map_smul,add_smul,smul_mul_assoc,one_mul]

section Injections
variable [Nontrivial R]
theorem forward_inj (i : Three) {L : V →ₗ[ZMod p] R} (hL : Function.Injective L) :
    Function.Injective (forward i L) := by
  intro g h he
  obtain ⟨a,b,c⟩ := tri_inj i he
  have u := hL a
  have v : g.y = h.y := smul_left_injective _ (one_ne_zero (α:=R)) b
  have w := hL c
  rw [u,v] at w
  exact Pair.ext u v (sub_right_inj.mp w)

theorem backward_inj (i : Three) {L : V →ₗ[ZMod p] R} (hL : Function.Injective L) :
    Function.Injective (backward i L) := by
  intro g h he
  obtain ⟨a,b,c⟩ := tri_inj i he
  exact Pair.ext (hL b) (smul_left_injective _ (one_ne_zero (α:=R)) a) (hL c)

end Injections

theorem forward_row (i : Three) (L : V →ₗ[ZMod p] R) (u : V) :
    forward i L (Pair.row u) = root (next_ne i) (L u) := by
  simp [forward,Pair.row,tri,root_zero]

theorem forward_line (i : Three) (L : V →ₗ[ZMod p] R) (b : ZMod p) :
    forward i L (Pair.line b) = root (next_ne (BitGame.next i)) (b • (1:R)) := by
  simp [forward,Pair.line,tri,root_zero]

theorem backward_row (i : Three) (L : V →ₗ[ZMod p] R) (u : V) :
    backward i L (Pair.row u) = root (next_ne (BitGame.next i)) (L u) := by
  simp [backward,Pair.row,tri,root_zero]

theorem backward_line (i : Three) (L : V →ₗ[ZMod p] R) (b : ZMod p) :
    backward i L (Pair.line b) = root (next_ne i) (b • (1:R)) := by
  simp [backward,Pair.line,tri,root_zero]

end LinearTest.Hon.FiniteImage
