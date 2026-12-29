import LinearTest.AtomRoots
import LinearTest.Signal

/-!
# Point mass after rounding the marker (P (2.3), §2.3)

The multiplication and negative pin errors control the mass of a cyclic
color on the numbered points. The supplied central diagonal can have
arbitrary complex entries. Its distance from the upper generator appears
explicitly in the estimate.
-/

noncomputable section
namespace LinearTest.Atom
open Matrix Finset HS
open scoped Matrix MatrixGroups
attribute [local instance] Matrix.frobeniusNormedAddCommGroup

variable {p : ℕ} [NeZero p]

theorem upper_order (p : ℕ) : Signal.upper (ZMod p) ^ p = 1 := by
  have h (n : ℕ) : (Signal.upper (ZMod p) ^ n).val = !![1, (n : ZMod p); 0, 1] := by
    induction n with
    | zero =>
      rw [pow_zero]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    | succ n ih =>
      rw [pow_succ]
      change (Signal.upper (ZMod p) ^ n).val * (Signal.upper (ZMod p)).val = _
      rw [ih]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Signal.upper,Matrix.mul_apply, Fin.sum_univ_two,add_comm]
  apply Subtype.ext
  rw [h]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem table_order {H G : Type*} [Group H] [Group G] {d : G → G → ℝ}
    (hd : BiInvariant d) (ρ : H → G) {ε : ℝ}
    (hm : ∀ a b, d (ρ a * ρ b) (ρ (a * b)) ≤ ε)
    (x : H) {n : ℕ} (hn : x ^ n = 1) : d (ρ x ^ n) 1 ≤ (n : ℝ) * ε := by
  have hx (k : ℕ) : d (ρ x ^ k * ρ 1) (ρ (x ^ k)) ≤ (k : ℝ) * ε := by
    induction k with
    | zero => simp [hd.self]
    | succ k ih =>
      rw [pow_succ',mul_assoc,pow_succ',Nat.cast_succ,add_mul,one_mul]
      apply (hd.triangle _ (ρ x * ρ (x ^ k)) _).trans
      rw [hd.left]
      exact add_le_add ih (hm x (x ^ k))
  rw [← hd.right (ρ 1),one_mul]
  simpa only [hn] using hx n

variable {A : Type} [Fintype A] [DecidableEq A] {r : A → ℕ}

def markerBudget (p : ℕ) (V : U r) (c : A → ℂ) (ε : ℝ) : ℝ :=
  (2 + 2 * (p : ℝ)) * (‖V.val - diagA r c‖ / Real.sqrt (Fintype.card (Pt r))) + p * ε

theorem marker_near (ρ : SL(2,ZMod p) → U r) {ε : ℝ}
    (hm : ∀ a b, dist₂ (ρ a * ρ b) (ρ (a * b)) ≤ ε) (c : A → ℂ) :
    ∃ f : A → ZMod p,
      dist₂ (ρ (Signal.upper (ZMod p))) (phase (fun x : Pt r => f x.1)) ≤
        markerBudget p (ρ (Signal.upper (ZMod p))) c ε := by
  let V := ρ (Signal.upper (ZMod p))
  obtain ⟨f,hf⟩ := phase_round p V c
  have ho := table_order invariant ρ hm (Signal.upper (ZMod p)) (upper_order p)
  change ‖V.val ^ p - 1‖ / Real.sqrt (Fintype.card (Pt r)) ≤ _ at ho
  refine ⟨f,(div_le_div_of_nonneg_right hf (Real.sqrt_nonneg _)).trans ?_⟩
  rw [add_div,markerBudget,mul_div_assoc]
  exact add_le_add le_rfl ho

/-- In the vanishing-error regime the displayed lower bound tends to 1/36. -/
theorem marker_mass [Nonempty (Pt r)] (ρ : SL(2,ZMod p) → U r) {ε : ℝ}
    (hm : ∀ a b, dist₂ (ρ a * ρ b) (ρ (a * b)) ≤ ε) (c : A → ℂ) :
    let B := markerBudget p (ρ (Signal.upper (ZMod p))) c ε
    ∃ f : A → ZMod p,
      dist₂ (ρ (Signal.upper (ZMod p))) (phase (fun x : Pt r => f x.1)) ≤ B ∧
      (max 0 (2 - (9 * ε + dist₂ Signal.negId (ρ (Signal.center (ZMod p))) + 6 * B)))^2 / 144 ≤
        ((univ.filter fun x : Pt r => f x.1 ≠ 0).card : ℝ) / Fintype.card (Pt r) := by
  intro B
  obtain ⟨f,hf⟩ := marker_near ρ hm c
  have h := Signal.quantitative_mass (ZMod p) ρ hm (phase (fun x : Pt r => f x.1))
    (fun x => ZMod.stdAddChar (f x.1)) rfl (fun x => char_norm _)
  simp only [Ne,char_eq_one] at h
  refine ⟨f,hf,le_trans ?_ h⟩
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply pow_le_pow_left₀ (le_max_left _ _)
  exact max_le_max le_rfl (sub_le_sub_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hf (by norm_num))) _)

end LinearTest.Atom
