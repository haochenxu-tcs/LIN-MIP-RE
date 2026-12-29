import BlockNames

/-!
# Size and sampling of the concrete transformation in §10.1

The variable bound counts the image of the public naming map, so shared variables
are paid for at most once per occurrence. Each private block retains every row name.
-/
noncomputable section
namespace PZK.Blocks
open PZK.Labels PZK.Sampling LinearTest.Game Finset
open scoped BigOperators Classical

private abbrev Up (n : ℕ) := {p : Fin n × Fin n // p.1.val < p.2.val}

/-- A diagonal point or an increasing pair with an orientation gives
distinct points of the full square. -/
private theorem upper_triangle (n : ℕ) :
    n + Fintype.card (Up n) * 2 ≤ n * n := by
  let e : Fin n ⊕ (Up n × Bool) → Fin n × Fin n
    | .inl i => (i,i)
    | .inr (p,false) => p.val
    | .inr (p,true) => p.val.swap
  let f (p : Fin n × Fin n) : Fin n ⊕ (Up n × Bool) :=
    if h : p.1.val < p.2.val then .inr (⟨p,h⟩,false)
    else if h' : p.2.val < p.1.val then .inr (⟨p.swap,h'⟩,true)
    else .inl p.1
  have hf : Function.LeftInverse f e := by
    rintro (i|⟨⟨⟨i,j⟩,h⟩,(_|_)⟩)
    · simp [f,e]
    · change i < j at h
      simp [f,e,h]
    · change i < j at h
      simp [f,e,h,not_lt.mpr (le_of_lt h)]
  simpa only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] using
    Fintype.card_le_of_injective e hf.injective

variable (G : LCS) (h : ArityFour G)

include h in
theorem index_card (r : Support G) : Fintype.card (Ix G r) ≤ 20 := by
  rw [Fintype.card_fin]
  exact Nat.mul_le_mul_left 5 (h r.val)

include h in
theorem slot_card (r : Support G) : Fintype.card (Slot G r) ≤ 210 := by
  rw [Fintype.card_sum]
  have hcount : Fintype.card (Ix G r) + Fintype.card (Pairs G r) * 2 ≤
      Fintype.card (Ix G r) * Fintype.card (Ix G r) := by
    rw [Fintype.card_fin]
    exact upper_triangle _
  have hsize := index_card G h r
  have hsquare := Nat.mul_le_mul hsize hsize
  omega

include h in
theorem row_card : Fintype.card (Row G) ≤ 210 * Fintype.card (Support G) + 1 := by
  rw [Fintype.card_option, Fintype.card_sigma]
  refine Nat.add_le_add_right ?_ 1
  simpa only [sum_const, card_univ, smul_eq_mul, mul_comm] using
    sum_le_sum (s := univ) (fun r _ => slot_card G h r)

include h in
theorem public_card : Fintype.card (Public G) ≤ 230 * Fintype.card (Support G) + 1 := by
  apply (Fintype.card_range_le (item G)).trans
  rw [Fintype.card_option, Fintype.card_sigma]
  refine Nat.add_le_add_right ?_ 1
  have hw (r : Support G) : Fintype.card (Ix G r ⊕ Slot G r) ≤ 230 := by
    rw [Fintype.card_sum]
    exact Nat.add_le_add (index_card G h r) (slot_card G h r)
  simpa only [sum_const, card_univ, smul_eq_mul, mul_comm] using
    sum_le_sum (s := univ) (fun r _ => hw r)

/-- Sample the original row, then spend eight bits on the block and singleton. -/
def draw : Tape (G.tape+8) → Row G :=
  (blocks (Slot G) (slot_card G h) (base G) (base_surj G)).choose

theorem draw_surj : Function.Surjective (draw G h) :=
  (blocks (Slot G) (slot_card G h) (base G) (base_surj G)).choose_spec.1

/-- Equation (203) for this game, before the final renumbering. -/
theorem draw_loss (f : Row G → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (𝔼 b, delta (Slot G) f (base G b)) ≤ 256 * (𝔼 b, f (draw G h b)) :=
  (blocks (Slot G) (slot_card G h) (base G) (base_surj G)).choose_spec.2.1 f hf

theorem draw_exact : ExactSlots (Slot G) (base G) (draw G h) :=
  (blocks (Slot G) (slot_card G h) (base G) (base_surj G)).choose_spec.2.2

end PZK.Blocks
