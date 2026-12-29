import LinearTest.RunRE

/-! # Finiteness of all table spaces for prescribed periods
There is no arbitrary real datum in a candidate. The inner auxiliary
array is indexed by the computed branch at that pair of outer roots.
-/
namespace LinearTest.Run
open Valuation (Charts)
open Arithmetic
variable {L M : ℕ} [NeZero L] [NeZero M]

local instance finite_charts {A : Type} [Finite A] : Finite (Charts M A) :=
  Finite.of_injective (fun T : Charts M A => (T.x,T.y,T.s)) (by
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

local instance finite_external : Finite (External L M) :=
  Finite.of_injective (fun T : External L M => (T.F,T.Z,T.B)) (by
    rintro ⟨x,y,z⟩ ⟨x',y',z'⟩
    simp)

local instance finite_nested {P R : Register M} : Finite (Nested P R) :=
  Finite.of_injective (fun T : Nested P R => (T.d,T.V,T.X,T.table,T.Q)) (by
    rintro ⟨a,b,c,d,e⟩ ⟨a',b',c',d',e'⟩
    simp)

theorem finite_tables {k : ℕ} (H : PolyGate.Poly k) (L M : ℕ) [NeZero L] [NeZero M] :
    Finite (Tables H L M) := by
  let F := fun P : Reg H → Register M =>
    (Fin (Circuit H).length → Corr M) × (∀ i, Nested (P (.old i)) (P .scale)) × External L M
  haveI (P : Reg H → Register M) : Finite (F P) := by unfold F; infer_instance
  refine Finite.of_injective (fun T : Tables H L M => (⟨T.P,T.Q,T.inner,T.ext⟩ : Sigma F)) ?_
  rintro ⟨a,b,c,d⟩ ⟨a',b',c',d'⟩ h
  dsimp only at h
  obtain ⟨he,ht⟩ := Sigma.mk.inj h
  subst a'
  have ht' := eq_of_heq ht
  simp only [Prod.mk.injEq] at ht'
  rcases ht' with ⟨rfl,rfl,rfl⟩
  rfl

end LinearTest.Run
