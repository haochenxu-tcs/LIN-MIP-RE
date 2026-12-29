import TupleTables
import LinearTest.RunPerfect

/-!
# Finite-alphabet test for a tuple certificate

There are eight common cyclic coordinates. A single conjunction checks
the fixed outer circuit and the active nested circuit for each old wire.
The nested circuits use the very same first pair of outer roots. This
adapts the executable experiment in LinearTest.RunJoint to a general
finite-input predicate without a one-dimensional external code test.
-/

noncomputable section
namespace PZK.Tuple.Template
open LinearTest LinearTest.Run Finset
open scoped BigOperators
set_option maxHeartbeats 1000000

variable {n : ℕ} {R : (Fin n → ℕ) → Prop} (A : Template R)

structure Candidate (M : ℕ) [NeZero M] where
  P : A.Reg → Register M
  Q : Fin (Registers.compile A.gates).length → Corr M
  inner : ∀ i, Nested (P (.old i)) (P .scale)

variable {M : ℕ} [NeZero M]

local instance : Fintype A.W := A.finite
local instance : DecidableEq A.W := Classical.typeDecidableEq _

namespace Candidate
variable {A} (D : A.Candidate M)

def read (j : A.Reg) : GateFit.Wire M := (D.P j).read

def outer : Root M M → Bool :=
  check .unit D.P (Registers.compile A.gates) D.Q

def accept (z : Root M M × Root M M) : Bool :=
  D.outer z.1 && decide (∀ i, nestedTest (D.inner i) z.1.1 z.2 = true)

variable {ξ : ℝ}

theorem outer_rate (h : rate D.accept ≤ ξ) : rate D.outer ≤ ξ :=
  proj_left h _ (fun _ _ he => (Bool.and_eq_true _ _ |>.mp he).1)

theorem inner_rate (h : rate D.accept ≤ ξ) (i : A.W) :
    (𝔼 z, rate (nestedTest (D.inner i) z)) ≤ ξ := by
  have hb := subrate (d := fun z => nestedTest (D.inner i) z.1.1 z.2) h (by
    intro z he
    have ha : ∀ j, nestedTest (D.inner j) z.1.1 z.2 = true := by
      exact of_decide_eq_true ((Bool.and_eq_true _ _).mp he).2
    exact ha i)
  simpa only [rate,mean_pair,Fintype.expect_const] using hb

theorem measurements (h : rate D.accept ≤ ξ) (hs : ξ < 1) :
    A.Measurements 1 ξ D.read := by
  obtain ⟨hw,hu,hg⟩ := check_tests (M := M) (α := A.Reg) (ξ := ξ)
    .unit D.P (Registers.compile A.gates) D.Q (D.outer_rate h) hs
  exact ⟨(rate_nn _).trans h, hw,hu,hg,fun i =>
    inner_rates (D.inner i) (D.inner_rate h i)⟩

theorem decode (h : rate D.accept ≤ 1 / 10^22) :
    (D.read .scale).w ≠ 0 ∧ ∃ x, R x ∧ ∀ k, (D.read (.old (A.input k))).w =
      (D.read .scale).w * (x k : ℝ) :=
  A.decode (A.of_measurements (D.measurements h (by norm_num)) (by norm_num) (by norm_num))

end Candidate

/-- All grid entries of the outer registers, including the three
rounded scalar tables, are preserved by this realization. -/
theorem realize {I : Type} {d : ℝ} {x : I → Fin n → ℕ} {T : I → A.Reg → GateFit.Wire M}
    (h : A.Honest d x T) (i : I) :
    ∃ D : A.Candidate M, D.read = T i ∧ (∀ j, D.P j = encReg (T i j)) ∧ ∀ z, D.accept z := by
  let B := fun j => encReg (T i j)
  have hr (j) : (B j).read = T i j := reg_rt ((h.gates i).wires j)
  obtain ⟨Q,hQ⟩ := exact_encoded (h.gates i)
  obtain ⟨one,root,scale,hn⟩ := h.nested
  have hi (j : A.W) : ∃ U : Nested (B (.old j)) (B .scale), ∀ z t, nestedTest U z t := by
    apply exact_nested (one := one) (root := root) (scale := scale)
    · rw [hr]
      exact (h.gates i).tests.wire _
    · rw [hr]
      exact (h.gates i).tests.wire _
    · rw [hr,hr]
      exact hn i j
  choose U hU using hi
  let D : A.Candidate M := ⟨B,Q,U⟩
  refine ⟨D,funext hr,fun _ => rfl,fun z => ?_⟩
  apply (Bool.and_eq_true _ _).mpr
  exact ⟨hQ z.1,decide_eq_true (fun j => hU j z.1.1 z.2)⟩

/- The same finite alphabets as in LinearTest.RunFinite, with the
tuple template replacing the old unary register system. -/
local instance finite_charts {B : Type} [Finite B] : Finite (Valuation.Charts M B) :=
  Finite.of_injective (fun T : Valuation.Charts M B => (T.x,T.y,T.s)) (by
    rintro ⟨x,y,z⟩ ⟨x',y',z'⟩
    simp)

local instance finite_probe : Finite (Probe3 M) :=
  Finite.of_injective (fun T : Probe3 M => (T.f,T.g,T.h)) (by
    rintro ⟨x,y,z⟩ ⟨x',y',z'⟩
    simp)

local instance finite_raw : Finite (Raw M) :=
  Finite.of_injective (fun T : Raw M => (T.W,T.a)) (by
    rintro ⟨x,y⟩ ⟨x',y'⟩
    simp)

local instance finite_reg : Finite (Register M) :=
  Finite.of_injective (fun T : Register M => (T.toRaw,T.B,T.b)) (by
    rintro ⟨x,y,z⟩ ⟨x',y',z'⟩
    simp)

local instance finite_nested {P R : Register M} : Finite (Nested P R) :=
  Finite.of_injective (fun T : Nested P R => (T.d,T.V,T.X,T.table,T.Q)) (by
    rintro ⟨a,b,c,d,e⟩ ⟨a',b',c',d',e'⟩
    simp)

theorem finite_candidate (M : ℕ) [NeZero M] : Finite (A.Candidate M) := by
  let F := fun P : A.Reg → Register M =>
    (Fin (Registers.compile A.gates).length → Corr M) × (∀ i, Nested (P (.old i)) (P .scale))
  haveI (P : A.Reg → Register M) : Finite (F P) := by unfold F; infer_instance
  refine Finite.of_injective (fun D : A.Candidate M => (⟨D.P,D.Q,D.inner⟩ : Sigma F)) ?_
  rintro ⟨a,b,c⟩ ⟨a',b',c'⟩ h
  dsimp only at h
  obtain ⟨he,ht⟩ := Sigma.mk.inj h
  subst a'
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (eq_of_heq ht)
  rfl

end PZK.Tuple.Template
