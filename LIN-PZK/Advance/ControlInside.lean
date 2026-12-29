import Advance.ControlUniversal

/-! Realize the native and guard groups inside one arbitrary target.
The signs are those of ChartsRecovery.word_sequence. -/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 220000
namespace LinearTest.Hon.Generate.Center
open Test Words BitGame Draw ChartsRecovery Atom
open scoped Classical Matrix
variable {r : ℕ} {G J : Type} [Group G]

theorem closure_mark {I : Type} (a : I → G) :
    Subgroup.closure (Set.range a) = (FreeGroup.lift a).range := by
  rw [← OuterKit.range_generated _ _ (FreeGroup.closure_range_of I)]
  simp only [FreeGroup.lift.of]

theorem mark_mem {I : Type} (a : I → G) (x : I) :
    a x ∈ (FreeGroup.lift a).range :=
  ⟨FreeGroup.of x,FreeGroup.lift.of⟩

variable (u : Controls r → G)

def internal (x : Ground r) : nativeImage u := ⟨nativeMark u x,mark_mem _ _⟩

theorem internal_closure :
    Subgroup.closure (Set.range (internal u)) = ⊤ :=
  OuterKit.generate_inside _ _ (closure_mark (nativeMark u))

theorem internal_word (w : W (Ground r)) :
    (word (orient (internal u)) w).val = word (orient (nativeMark u)) w :=
  (word_hom (nativeImage u).subtype (internal u) w).symm

theorem guard_le (s : Shape r) : guardImage u s ≤ nativeImage u := by
  unfold guardImage
  rw [← closure_mark]
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨x,rfl⟩
  unfold guardMark
  rw [rename_eval]
  apply Subgroup.inv_mem
  exact ⟨FreeGroup.mk (guardWord s x),Recovery.eval_word _ _⟩

def guards (s : Shape r) := (guardImage u s).subgroupOf (nativeImage u)

def guarded (s : Shape r) (x : Ground r) : guards u s :=
  let e : guardMark u s x ∈ guardImage u s := mark_mem _ _
  ⟨⟨guardMark u s x,guard_le _ _ e⟩,e⟩

theorem guarded_eval (s : Shape r) (x : Ground r) :
    (word (orient (internal u)) (guardWord s x))⁻¹ = (guarded u s x).val := by
  apply Subtype.ext
  rw [Subgroup.coe_inv,internal_word]
  change _ = guardMark u s x
  rw [guardMark,rename_eval]
  rfl

theorem guarded_closure (s : Shape r) :
    Subgroup.closure (Set.range (guarded u s)) = ⊤ := by
  apply OuterKit.generate_inside
  apply Subgroup.map_injective (nativeImage u).subtype_injective
  rw [MonoidHom.map_closure,← Set.range_comp]
  change Subgroup.closure (Set.range (guardMark u s)) =
    Subgroup.map (nativeImage u).subtype ((guardImage u s).subgroupOf (nativeImage u))
  rw [Subgroup.subgroupOf_map_subtype,inf_eq_left.mpr (guard_le u s)]
  exact closure_mark (guardMark u s)

theorem guards_property (s : Shape r) (ht : RelativeT.Property (guardImage u s) ⊤) :
    RelativeT.Property (guards u s) ⊤ := by
  let e := (Subgroup.subgroupOfEquivOfLe (guard_le u s)).symm
  exact Levi.quotient_property ht e.toMonoidHom e.surjective

def inverseShift (z : Lattice r) : nativeImage u :=
  (⟨shifts (letter u) z,shifts_native u z⟩ : nativeImage u)⁻¹

variable {u} {V : J → Shape r} {F : Finset (Lattice r)}
    (h : Certified V F u)

include h

theorem inverseShift_add (x y : Lattice r) :
    inverseShift u (x+y) = inverseShift u x * inverseShift u y := by
  apply Subtype.ext
  change (shifts (letter u) (x+y))⁻¹ = (shifts (letter u) x)⁻¹ * (shifts (letter u) y)⁻¹
  rw [add_comm,h.add,mul_inv_rev]

theorem inverseShift_central (x : Lattice r) (g : nativeImage u) :
    inverseShift u x * g = g * inverseShift u x := by
  obtain ⟨y,hy⟩ := g.property
  have he := h.central x (rename Sum.inl (OuterKit.syntaxOf y))
  rw [rename_eval,OuterKit.syntax_eval] at he
  change Commute _ (FreeGroup.lift (nativeMark u) y) at he
  rw [hy] at he
  exact Subtype.ext he.inv_left.eq

theorem inverseShift_kernel (j : J) (z : Lattice r) (hz : z ᵥ* (V j).v = 0) :
    inverseShift u z ∈ guards u (V j) := by
  apply Subgroup.inv_mem
  exact h.kernel j z hz

theorem inverseShift_word (z : Lattice r) (hz : z ∈ F) :
    (word (orient (internal u)) (Draw.translate z))⁻¹ = inverseShift u z := by
  have he := h.offsets z hz
  rw [move,rename_eval] at he
  apply Subtype.ext
  rw [Subgroup.coe_inv,internal_word]
  exact congrArg Inv.inv he

end LinearTest.Hon.Generate.Center
