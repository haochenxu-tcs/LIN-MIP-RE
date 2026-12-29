import LinearTest.Marker

/-!
# Encoding group elements by two involutions, with the negative pin (P §§2.2–3)

Use the left regular representation, marked by the left translation by a
central involution. For a particular g, choose origins of the left action
of its centralizer H on G. Inverting the H-coordinate on each orbit conjugates
g to its inverse while commuting with the mark. Both factors then act on
the negative component of the same finite permutation space.
-/

noncomputable section
namespace LinearTest.ReflectGroup

open Function Equiv Marker

variable {G : Type*} [Group G]

def turn (H : Subgroup G) (x : G) : G :=
  H.subtype (coord H.subtype x)⁻¹ * origin H.subtype x

theorem turn_sq (H : Subgroup G) : Involutive (turn H) := by
  have hi : Injective H.subtype := Subtype.val_injective
  intro x
  simp only [turn, coord_mul _ hi, coord_origin _ hi, mul_one, origin_mul,
    origin_origin, inv_inv, decompose]

theorem turn_mul (H : Subgroup G) (a : G) (ha : a ∈ H)
    (hc : ∀ x ∈ H, x * a = a * x) (y : G) :
    turn H (a * y) = a⁻¹ * turn H y := by
  have hi : Injective H.subtype := Subtype.val_injective
  let b : H := ⟨a,ha⟩
  have he : b * coord H.subtype y = coord H.subtype y * b :=
    Subtype.ext (hc _ (coord H.subtype y).property).symm
  change turn H (H.subtype b * y) = (H.subtype b)⁻¹ * turn H y
  rw [turn, turn, coord_mul _ hi, origin_mul, he, mul_inv_rev, map_mul, map_inv, mul_assoc]

def pairing (j : G) (hne : j ≠ 1) (hj : j * j = 1) : Pairing G where
  j := Equiv.mulLeft j
  invol x := by change j * (j * x) = x; rw [← mul_assoc, hj, one_mul]
  free x h := hne (mul_right_cancel ((show j * x = x from h).trans (one_mul x).symm))

variable (j : G) (hne : j ≠ 1) (hj : j * j = 1) (hc : ∀ x, x * j = j * x)

def regular : G →* (pairing j hne hj).Central where
  toFun g := ⟨Equiv.mulLeft g, Subgroup.mem_centralizer_singleton_iff.mpr (by
    apply Equiv.ext
    intro x
    change g * (j * x) = j * (g * x)
    rw [← mul_assoc, hc g, mul_assoc])⟩
  map_one' := Subtype.ext (Equiv.ext fun x => one_mul x)
  map_mul' g h := Subtype.ext (Equiv.ext fun x => mul_assoc g h x)

theorem regular_injective : Injective (regular j hne hj hc) := by
  intro x y h
  have he : x * 1 = y * 1 := Equiv.congr_fun (congrArg Subtype.val h) (1 : G)
  exact mul_right_cancel he

theorem regular_pin : regular j hne hj hc j = (pairing j hne hj).marker := rfl

theorem reverser (g : G) :
    ∃ b : (pairing j hne hj).Central,
      b * b = 1 ∧ b * regular j hne hj hc g = (regular j hne hj hc g)⁻¹ * b := by
  let H := Subgroup.centralizer ({g} : Set G)
  have hjH : j ∈ H := Subgroup.mem_centralizer_singleton_iff.mpr (hc g).symm
  have hgH : g ∈ H := Subgroup.mem_centralizer_singleton_iff.mpr rfl
  let B : Equiv.Perm G := ⟨turn H,turn H,turn_sq H,turn_sq H⟩
  have hB : B ∈ (pairing j hne hj).Central := by
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    apply Equiv.ext
    intro x
    change turn H (j * x) = j * turn H x
    rw [turn_mul H j hjH (fun a _ => hc a), inv_eq_of_mul_eq_one_right hj]
  refine ⟨⟨B,hB⟩, Subtype.ext (Equiv.ext (turn_sq H)), ?_⟩
  rw [← map_inv]
  apply Subtype.ext
  apply Equiv.ext
  intro x
  exact turn_mul H g hgH (fun _ ha => Subgroup.mem_centralizer_singleton_iff.mp ha) x

theorem factor (g : G) :
    ∃ a b : (pairing j hne hj).Central, a * a = 1 ∧ b * b = 1 ∧ regular j hne hj hc g = a * b := by
  obtain ⟨b,hb,he⟩ := reverser j hne hj hc g
  let u := regular j hne hj hc g
  refine ⟨u * b,b,?_,hb,by rw [mul_assoc, hb, mul_one]⟩
  rw [mul_assoc, ← mul_assoc b, show b * u = u⁻¹ * b from he, mul_assoc, hb, mul_one, mul_inv_cancel]

include hne hj hc in
/-- A single faithful image with a prescribed central pin and length-two
factorizations for all elements at once. -/
theorem extend [Finite G] :
    ∃ (P : Pairing G) (ρ : G →* P.Central), Injective ρ ∧ ρ j = P.marker ∧
      Nonempty P.Index ∧ Finite P.Index ∧ Finite P.Central ∧
      ∀ g, ∃ a b : P.Central, a * a = 1 ∧ b * b = 1 ∧ ρ g = a * b := by
  classical
  letI := Fintype.ofFinite G
  exact ⟨pairing j hne hj, regular j hne hj hc, regular_injective j hne hj hc,
    regular_pin j hne hj hc, ⟨(pairing j hne hj).idx 1⟩, inferInstance, inferInstance,
    factor j hne hj hc⟩

end LinearTest.ReflectGroup
