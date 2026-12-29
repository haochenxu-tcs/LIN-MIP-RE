import TupleGates
import LinearTest.HaltingTables

/-!
# A single scale for all local certificates in §3.2

The universal circuit is selected once for an enumerable predicate. All
instances use the same list of gates. Choosing one small scale for the
product index type I × W keeps every register bounded and identifies every
equal exposed integer with the very same rational value, even if it has a
different position in another instance.
-/

namespace PZK.Tuple
open LinearTest LinearTest.Registers

variable {n : ℕ}

structure Template (P : (Fin n → ℕ) → Prop) where
  W : Type
  finite : Fintype W
  gates : List (Gate W)
  input : Fin n → W
  complete : ∀ x, P x → ∃ f : W → ℚ, Solves gates f ∧
    (∀ i, f (input i) = (x i : ℚ)) ∧ ∀ j, ∃ z : ℤ, f j = z
  sound : ∀ f : W → ℚ, Solves gates f → (∀ j, ∃ z : ℤ, f j = z) →
    ∃ x, P x ∧ ∀ i, f (input i) = (x i : ℚ)

theorem exists_template (P : (Fin n → ℕ) → Prop) (h : REPred P) :
    ∃ A : Template P, Function.Injective A.input := by
  obtain ⟨W,fw,C,v,hi,hf,hr⟩ := injective_of_dioph P ((DPRM.dioph_iff_re P).mpr h)
  exact ⟨⟨W,fw,C,v,hf,hr⟩,hi⟩

noncomputable def template (P : (Fin n → ℕ) → Prop) (h : REPred P) : Template P :=
  (exists_template P h).choose

theorem injective_input (P : (Fin n → ℕ) → Prop) (h : REPred P) :
    Function.Injective (template P h).input := (exists_template P h).choose_spec

namespace Template

variable {P : (Fin n → ℕ) → Prop} (A : Template P)

abbrev Reg := Wire A.W A.gates.length

theorem lift_all {I : Type} [Fintype I] (x : I → Fin n → ℕ)
    (hx : ∀ i, P (x i)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (d : ℚ) (r : I → A.Reg → ℚ), 0 < d ∧ (d : ℝ) < ε ∧
      ∀ i, Solves (compile A.gates) (r i) ∧ r i .unit = 1 ∧
        r i .scale = d ∧ (∀ j, |r i j| ≤ 2) ∧
        (∀ k, r i (.old (A.input k)) = d * (x i k : ℚ)) ∧
        ∀ j, ∃ z : ℤ, r i (.old j) / d = z := by
  letI : Fintype A.W := A.finite
  choose f hf hv hi using fun i => A.complete (x i) (hx i)
  let vals (p : I × A.W) := f p.1 p.2
  obtain ⟨a,ha,ha2,hd,hd1,hs,hb⟩ := shrink vals hε
  let d := 2 - a*a
  have bound (i : I) (j : A.W) : |d * f i j| ≤ 1 := hb (i,j)
  refine ⟨d, fun i => Registers.encode A.gates (f i) a, hd, hs, ?_⟩
  intro i
  refine ⟨encode_solves (hf i) _, rfl, rfl, ?_, ?_, ?_⟩
  · intro w
    cases w with
    | unit => norm_num [Registers.encode]
    | two => norm_num [Registers.encode]
    | root => simpa only [Registers.encode,abs_of_pos ha] using ha2
    | square =>
      simp only [Registers.encode,abs_of_pos (mul_pos ha ha)]
      linarith
    | scale =>
      simp only [Registers.encode,abs_of_pos hd]
      linarith
    | old j => exact (bound i j).trans (by norm_num)
    | product k =>
      exact (aux_bound hd hd1 (bound i) (A.gates.get k)).trans (by norm_num)
  · intro k
    change d * f i (A.input k) = _
    rw [hv]
  · intro j
    change ∃ z : ℤ, d * f i j / d = z
    rw [mul_div_cancel_left₀ _ hd.ne']
    exact hi i j

/-- Soundness needs no bound on the recovered scale or the auxiliary wires. -/
theorem recover (r : A.Reg → ℚ) (hs : Solves (compile A.gates) r)
    (hi : ∀ j, ∃ z : ℤ, r (.old j) / r .scale = z) :
    r .scale ≠ 0 ∧ ∃ x, P x ∧ ∀ k, r (.old (A.input k)) = r .scale * (x k : ℚ) := by
  obtain ⟨hne,hf⟩ := Registers.sound hs
  obtain ⟨x,hx,hv⟩ := A.sound _ hf hi
  refine ⟨hne,x,hx,fun k => ?_⟩
  rw [← hv, decode, mul_div_cancel₀ _ hne]

/-- Form used when the scalar probes return frequencies rather than
physical values. The constant 1024 cancels in every old register ratio. -/
theorem recover_frequency (r : A.Reg → ℚ) (w : A.Reg → ℝ)
    (hs : Solves (compile A.gates) r)
    (hw : ∀ j, (r j : ℝ) = 1024 * w j)
    (hi : ∀ j, ∃ z : ℤ, w (.old j) / w .scale = z) :
    w .scale ≠ 0 ∧ ∃ x, P x ∧ ∀ k, w (.old (A.input k)) = w .scale * (x k : ℝ) := by
  have hint (j) : ∃ z : ℤ, r (.old j) / r .scale = z := by
    obtain ⟨z,hz⟩ := hi j
    refine ⟨z,?_⟩
    have he : (r (.old j) : ℝ) / (r .scale : ℝ) = (z : ℝ) := by
      rw [hw,hw,mul_div_mul_left _ _ (by norm_num : (1024 : ℝ) ≠ 0),hz]
    exact_mod_cast he
  obtain ⟨hne,x,hx,hv⟩ := A.recover r hs hint
  refine ⟨?_,x,hx,fun k => ?_⟩
  · have h : (r .scale : ℝ) ≠ 0 := by exact_mod_cast hne
    rw [hw] at h
    exact right_ne_zero_of_mul h
  · have h : (r (.old (A.input k)) : ℝ) = (r .scale : ℝ) * (x k : ℝ) := by
      exact_mod_cast hv k
    rw [hw,hw,mul_assoc] at h
    exact mul_left_cancel₀ (by norm_num : (1024:ℝ) ≠ 0) h

end Template
end PZK.Tuple
