import Advance.UnitMean

/-! A componentwise shift gives an actual permutation of the ambient set,
acting identically on every uncovered point. -/
noncomputable section
namespace LinearTest.Path.Halo
open Matrix Finset Equiv PanelRepair ExpanderMass
open scoped Matrix Classical Topology
attribute [local instance] Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace
set_option maxHeartbeats 750000

variable {Z I : Type} [Fintype Z] [Fintype I]
  {B : I → Type} [∀ i, Fintype (B i)]
  {L : I → Type} [∀ i, Group (L i)] [∀ i, Fintype (L i)]
  (e : ∀ i, B i ↪ Z) (he : Separate e) (P : ∀ i, Free (L i) (B i))


private theorem complete_missing (e : ∀ i, B i ↪ Z) (P : ∀ i, Free (L i) (B i))
    (a : ∀ i, L i) (V : Z → Z) (x : Z) (hx : x ∈ missing e) :
    completeShifts (fun i => e i) (shifts e P) V a x = V x := by
  unfold completeShifts
  exact dif_neg (fun h => hx h.choose.1 ⟨h.choose.2,h.choose_spec⟩)

include he in
private theorem complete_inverse (a b : ∀ i, L i) (hab : ∀ i, a i * b i = 1) (x : Z) :
    completeShifts (fun i => e i) (shifts e P) id a
      (completeShifts (fun i => e i) (shifts e P) id b x) = x := by
  by_cases h : ∃ i, x ∈ Set.range (e i)
  · obtain ⟨i,y,rfl⟩ := h
    rw [completeShifts_at (fun i => e i) (separate_inj e he)]
    unfold shifts
    rw [completeShifts_at (fun i => e i) (separate_inj e he)]
    exact congrArg (e i) (by rw [← (P i).mul,hab,(P i).one])
  · have hh : x ∈ missing e := fun i hi => h ⟨i,hi⟩
    rw [complete_missing e P b id x hh,id_eq,complete_missing e P a id x hh,id_eq]

def assemble (he : Separate e) (a : ∀ i, L i) : Perm Z where
  toFun := completeShifts (fun i => e i) (shifts e P) id a
  invFun := completeShifts (fun i => e i) (shifts e P) id (fun i => (a i)⁻¹)
  left_inv := complete_inverse e he P _ _ (fun _ => inv_mul_cancel _)
  right_inv := complete_inverse e he P _ _ (fun _ => mul_inv_cancel _)

theorem assemble_at (a : ∀ i, L i) (i : I) (x : B i) :
    assemble e P he a (e i x) = e i ((P i).act (a i) x) :=
  completeShifts_at (fun i => e i) (separate_inj e he) _ _ _ _ _

theorem assemble_missing (a : ∀ i, L i) (x : Z) (hx : x ∈ missing e) :
    assemble e P he a x = x :=
  complete_missing e P _ id x hx

theorem assemble_error (V : Z → Z) (a : ∀ i, L i) :
    density {z | V z ≠ assemble e P he a z} ≤
      density (missing e) + shiftErrors (fun i => e i) (shifts e P) V a / Fintype.card Z := by
  let W := completeShifts (fun i => e i) (shifts e P) V a
  have h : density {z | V z ≠ W z} = shiftErrors (fun i => e i) (shifts e P) V a /
      Fintype.card Z := by
    rw [← completeShifts_errors (fun i => e i) (separate_inj e he),sum_pointDisagree]
    unfold density points
    congr 3
    ext z
    simp only [mem_filter,Set.mem_setOf_eq]
    rfl
  rw [← h]
  apply density_union_bound
  intro x hx
  by_cases hy : ∃ i, x ∈ Set.range (e i)
  · obtain ⟨i,y,rfl⟩ := hy
    right
    change V (e i y) ≠ W (e i y)
    unfold W
    rw [completeShifts_at (fun i => e i) (separate_inj e he)]
    change V (e i y) ≠ assemble e P he a (e i y) at hx
    rwa [assemble_at] at hx
  · exact Or.inl fun i hi => hy ⟨i,hi⟩

theorem assembled_mode [DecidableEq Z] [Nonempty Z] (V : Z → Z) (M : Matrix Z Z ℂ)
    (hm : columnShifts (fun i => e i) (shifts e P) M) :
    density {z | V z ≠ assemble e P he (mode e P V) z} ≤
      density (missing e) + Internal.delta (pointColumns V) M :=
  (assemble_error e he P V _).trans (add_le_add le_rfl (mean_mistakes e he P V M hm))

end LinearTest.Path.Halo
