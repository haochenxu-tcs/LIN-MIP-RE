import Advance.FlagIndex

/-! Pull the genuine action on the original flags through the injective
coordinate map. An arbitrary elementwise choice of compatible permutations
on the triangle code suffices, since the flag action is uniquely determined. -/
noncomputable section
namespace LinearTest.Repair.Cover
open Finset BitGame Character Equiv
open scoped BigOperators Classical Topology
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 410000

variable {p M : ℕ} [Fact p.Prime] {δ η : ℝ} {A : Source p} (D : Cover A M δ η) (q : ℕ)

variable {L : Type} [CommGroup L] [MulAction L A.F] (ha : D.Acts q L)
include ha

theorem move_exists (a : L) (x : Fin (D.count q)) :
    ∃ i, D.event q i = a • D.event q x := by
  obtain ⟨π,hπ,_⟩ := ha a
  apply D.event_range q (π (D.triAt q x))
  change a • D.event q x ∈ D.embedding q (π (D.triAt q x))
  rw [← hπ]
  exact mem_map.mpr ⟨D.event q x,D.event_fiber q x,rfl⟩

def moveIndex (a : L) (x : Fin (D.count q)) :=
  Classical.choose (D.move_exists q ha a x)

theorem event_move (a : L) (x : Fin (D.count q)) :
    D.event q (D.moveIndex q ha a x) = a • D.event q x :=
  Classical.choose_spec (D.move_exists q ha a x)

def shifts : L →* Perm (Fin (D.count q)) where
  toFun a :=
    { toFun := D.moveIndex q ha a
      invFun := D.moveIndex q ha a⁻¹
      left_inv := fun x => D.event_inj q (by rw [event_move,event_move,inv_smul_smul])
      right_inv := fun x => D.event_inj q (by rw [event_move,event_move,smul_inv_smul]) }
  map_one' := by
    apply Equiv.ext
    intro x
    exact D.event_inj q ((D.event_move q ha 1 x).trans (one_smul L _))
  map_mul' a b := by
    apply Equiv.ext
    intro x
    apply D.event_inj q
    change D.event q (D.moveIndex q ha (a*b) x) =
      D.event q (D.moveIndex q ha a (D.moveIndex q ha b x))
    rw [event_move,event_move,event_move,mul_smul]

theorem event_shift (a : L) (x : Fin (D.count q)) :
    D.event q (D.shifts q ha a x) = a • D.event q x := D.event_move q ha a x

theorem flag_invariant : Invariant (pull _ (D.shifts q ha)) (D.flagCode q) := by
  rintro a _ ⟨g,hg,rfl⟩
  obtain ⟨π,hπ,hm⟩ := ha a⁻¹
  refine ⟨_,hm g hg,?_⟩
  funext x
  have hf : D.event q (D.shifts q ha a⁻¹ x) ∈ D.fiber q (π (D.triAt q x)) := by
    change _ ∈ D.embedding q (π (D.triAt q x))
    rw [← hπ,D.event_shift]
    exact mem_map.mpr ⟨D.event q x,D.event_fiber q x,rfl⟩
  have he : D.triAt q (D.shifts q ha a⁻¹ x) = π (D.triAt q x) := D.preserves_label q _ _ hf
  exact congrArg (fun z : D.Triangles q => g z.1 z.2) he.symm

omit ha in
theorem count_pos (h : 0 < D.density q) : 0 < D.count q := by
  rw [density_positions] at h
  by_contra! h0
  have hh : Fintype.card (D.Positions q) = 0 := Nat.eq_zero_of_le_zero h0
  simp [hh] at h

variable {B Ω : Type} [CommGroup B] (ρ : B →* L) (c : ℝ)
    (link : A.F → Ω) (g : D.Word q)

def patch : Patch Ω B p where
  size := D.count q
  link := link ∘ D.event q
  τ := (D.shifts q ha).comp ρ
  g := D.encode q g
  code := D.flagCode q
  d := ⌈c * D.count q⌉₊

theorem patch_fields (hc : ∀ f, f ∈ D.code q → f ≠ 0 → c ≤ D.relativeWeight q f)
    (hg : g ∈ D.code q) :
    let P := D.patch q ha ρ c link g
    c * P.size ≤ (P.d : ℝ) ∧ Invariant (pull _ P.τ) P.code ∧
      Minimum P.code P.d ∧ P.g ∈ P.code := by
  refine ⟨Nat.le_ceil _,?_,D.flag_min q hc,⟨g,hg,rfl⟩⟩
  intro a y hy
  have h := D.flag_invariant q ha (ρ a) y hy
  change (fun z => y (D.shifts q ha (ρ (a⁻¹)) z)) ∈ D.flagCode q
  rw [map_inv]
  exact h

theorem patch_cost (f : Ω → ZMod p) (X : A.Input) (hx : ∀ z, A.value X z = f (link z)) :
    repair (D.patch q ha ρ c link g) f = D.relativeError q X g := by
  rw [← D.encoded_error q X g,funext hx]
  rfl

end LinearTest.Repair.Cover
