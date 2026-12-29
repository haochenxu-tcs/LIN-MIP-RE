import Recovery.HonPhase
import Recovery.HonCoverage
import Recovery.HonMandatory
import LinearTest.InternalSample

/-! # The actual finite phase equations reach the approximate matrices

An arbitrary finite list of true integral tag equations is installed
in the sampler. Vanishing parity error then implies every one of these
equations in the normalized Hilbert--Schmidt limit, along any sequence
of instances. The list is not assumed to have a spectral gap.
-/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000
namespace LinearTest.Hon
open Draw Test Words BitGame ChartsRecovery Parity Filter
open scoped Classical Topology Matrix

variable {r k p : ℕ} {O J H I : Type} [Fintype J] [Fintype H]

def encodeEq (x : Equation (Outer r J H)) :=
  rel (rename keyName x.val.1) (rename keyName x.val.2)

theorem encodeEq_true (x : Equation (Outer r J H)) :
    word (Atom.orient value) (encodeEq x) = 1 := by
  rw [encodeEq,rel,MarkerWord.append,inv_eval,rename_eval,rename_eval,mul_inv_eq_one]
  simp only [value_key]
  exact x.property

def install (E : Finset (Equation (Outer r J H))) (R : Relators r J H) :
    Relators r J H where
  inner := (E.image (fun x => ⟨encodeEq x,encodeEq_true x⟩)) ∪ R.inner
  chart := R.chart

theorem install_has (E : Finset (Equation (Outer r J H))) (R : Relators r J H) (k : ℕ)
    (x : Equation (Outer r J H)) (hx : x ∈ E) :
    (relations k (install E R)).Has (.raw (encodeEq x)) :=
  ⟨.inl ⟨⟨encodeEq x,encodeEq_true x⟩,Finset.mem_union_left _
    (Finset.mem_image.mpr ⟨x,hx,rfl⟩)⟩,rfl⟩

theorem installed {p : ℕ} [Fact p.Prime] (σ : J → Shape r)
    (E : Finset (Equation (Outer r J (Generate.H r p J))))
    (R : Relators r J (Generate.H r p J)) (C : Lift.Laws (Generate.directionMap r p J))
    (k : ℕ) (x : Equation (Outer r J (Generate.H r p J))) (hx : x ∈ E) :
    (Generate.concrete k p σ (install E R) C).Has (.raw (encodeEq x)) := by
  obtain ⟨j,hj⟩ := install_has E R k x hx
  exact ⟨.inl (.inl (.inr j)),hj⟩

namespace System
variable (A : System r k J H) (B : Family r k O J)

theorem covers_eq (ℓ : ℕ) (x : Equation (Outer r J H)) (h : A.Has (.raw (encodeEq x))) :
    let D := A.presentation B ℓ
    Covered D.tests (fun i => rename (fun j => Sum.inl (D.g j i)) x.val.1)
      (fun i => rename (fun j => Sum.inl (D.g j i)) x.val.2) := by
  have hc := A.covers B ℓ (v := rename keyName x.val.1) (w := rename keyName x.val.2) h
  simp only [rename,List.map_map,Function.comp_def] at hc
  exact covered_mix (fun i => externalTests ((A.presentation B ℓ).name i) (A.pad B i).m)
    (Draw.Plan.carry_coverage (P := A.pad B) hc)

theorem presents (ℓ : ℕ) (E : Finset (Equation (Outer r J H)))
    (hi : ∀ x ∈ E, A.Has (.raw (encodeEq x))) :
    let D := A.presentation B ℓ
    Test.Presents D.tests (fun j i => .inl (D.g j i)) (equations E) := by
  dsimp only
  rintro _ ⟨x,hx,rfl⟩
  exact A.covers_eq B ℓ x (hi x hx)

end System

theorem concrete_presents (B : Family r k O J) (p : ℕ) [Fact p.Prime] (σ : J → Shape r)
    (E : Finset (Equation (Outer r J (Generate.H r p J))))
    (R : Relators r J (Generate.H r p J)) (C : Lift.Laws (Generate.directionMap r p J))
    (ℓ : ℕ) :
    let A := Generate.concrete k p σ (install E R) C
    let D := A.presentation B ℓ
    Test.Presents D.tests (fun j i => .inl (D.g j i)) (equations E) :=
  System.presents _ B ℓ E (installed σ E R C k)

end LinearTest.Hon

