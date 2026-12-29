import LinearTest.StabilizerMass

/-! # From old commutators and stability error to a free action locus -/
noncomputable section
namespace LinearTest.Stabilizer
open Stability ExpanderMass Finset Equiv
open scoped Classical BigOperators

variable {H X Y I : Type} [Group H] [Fintype H] [Fintype X] [Fintype I]
  (π : H →* Perm Y) (e : X ↪ Y) (V : H → Perm X)
  {δ κ η h : ℝ} (hd : ∀ a, (𝔼 x, fail (π a (e x)) (e (V a x))) ≤ δ)

include hd

omit [Fintype H] in
theorem fixed_transfer (a : H) :
    density {x | π a (e x) = e x} ≤ δ + density {x | V a x = x} := by
  have hsub : {x | π a (e x) = e x} ⊆
      {x | e (V a x) ≠ π a (e x)} ∪ {x | V a x = x} := by
    intro x hx
    by_cases he : V a x = x
    · exact Or.inr he
    exact Or.inl (fun h => he (e.injective (h.trans hx)))
  have hu := density_union_bound hsub
  rw [density_fail] at hu
  exact hu.trans (add_le_add_right (hd a) _)

theorem comm_transfer (s : Perm X) (T : Perm Y) (hT : ∀ x, T (e x) = e (s x))
    (hc : ∀ a, Hamming.d (V a * s) (s * V a) ≤ η) :
    error π e s T ≤ 2 * δ + η := by
  apply expect_le univ_nonempty
  intro a _
  let r (x : X) := fail (π a (e x)) (e (V a x))
  have hsr : (𝔼 x, r (s x)) = 𝔼 x, r x := Fintype.expect_equiv s _ _ (fun _ => rfl)
  have hh (x : X) : loss π T (e x) (e (s x)) a ≤
      r x + r (s x) + fail (s (V a x)) (V a (s x)) := by
    have h₁ : 0 ≤ r x := fail_nonneg _ _
    have h₂ : 0 ≤ r (s x) := fail_nonneg _ _
    have h₃ := fail_nonneg (s (V a x)) (V a (s x))
    by_cases hx : π a (e x) = e (V a x)
    · by_cases hy : π a (e (s x)) = e (V a (s x))
      · rw [loss,hx,hy,hT]
        have hfe : fail (e (s (V a x))) (e (V a (s x))) =
            fail (s (V a x)) (V a (s x)) := by simp [fail,e.injective.eq_iff]
        rw [hfe]
        exact le_add_of_nonneg_left (add_nonneg h₁ h₂)
      · have hh' : r (s x) = 1 := fail_ne hy
        rw [hh',loss,fail]
        split <;> linarith
    · have hh' : r x = 1 := fail_ne hx
      rw [hh',loss,fail]
      split <;> linarith
  have he := expect_le_expect (s := univ) (fun x _ => hh x)
  rw [expect_add_distrib,expect_add_distrib,hsr] at he
  have hcomm := hc a
  rw [Hamming.d,density_fail] at hcomm
  rw [two_mul]
  exact he.trans (add_le_add (add_le_add (hd a) (hd a)) hcomm)

theorem free_transfer [Nonempty X] (σ : I → Perm X) (T : I → Perm Y)
    (hT : ∀ j x, T j (e x) = e (σ j x))
    (hh : 0 < h) (he : Expands σ h)
    (hs : ∀ a : H, a ≠ 1 → density {x | V a x = x} ≤ κ)
    (hc : ∀ j a, Hamming.d (V a * σ j) (σ j * V a) ≤ η)
    (hb : δ + κ + 2 * (Fintype.card I * (2 * δ + η)) / h < 1) :
    1 - density {x | Free π (e x)} ≤ 2 * (Fintype.card I * (2 * δ + η)) / h := by
  have hu : total π e σ T ≤ Fintype.card I * (2 * δ + η) := by
    have hsum := sum_le_sum (s := univ) (fun j _ =>
      comm_transfer π e V hd (σ j) (T j) (hT j) (hc j))
    simpa only [sum_const,card_univ,nsmul_eq_mul] using hsum
  have hm := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 2)) hh.le
  exact (free_mass π e σ T hh he
    (fun a ha => (fixed_transfer π e V hd a).trans (add_le_add_left (hs a ha) δ))
    (lt_of_le_of_lt (add_le_add_left hm _) hb)).trans hm

/-- The original generators can always be extended by identity. -/
theorem free_old [Nonempty X] (σ : I → Perm X) (hh : 0 < h) (he : Expands σ h)
    (hs : ∀ a : H, a ≠ 1 → density {x | V a x = x} ≤ κ)
    (hc : ∀ j a, Hamming.d (V a * σ j) (σ j * V a) ≤ η)
    (hb : δ + κ + 2 * (Fintype.card I * (2 * δ + η)) / h < 1) :
    1 - density {x | Free π (e x)} ≤ 2 * (Fintype.card I * (2 * δ + η)) / h :=
  free_transfer π e V hd σ (fun j => (σ j).extendDomain (Equiv.ofInjective e e.injective))
    (fun j x => Perm.extendDomain_apply_image (σ j) (Equiv.ofInjective e e.injective) x)
    hh he hs hc hb

end LinearTest.Stabilizer
