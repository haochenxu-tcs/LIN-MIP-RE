import LinearTest.Disagreement
import LinearTest.Operator

/-!
# Agreement between the coefficient-matrix and density-matrix Born formulas

This gives a bridge from the pure-state, projective part of P §§3.1–3.2
to the general definitions in Game. It does not assume a purification or
projective dilation for a supplied mixed-state strategy.
-/
noncomputable section
namespace LinearTest.BornSchmidt

open Matrix Measurement
open scoped Matrix Kronecker ComplexOrder
attribute [local instance] Matrix.frobeniusNormedAddCommGroup

variable {m : Type} [Fintype m]

open Game

/-- A rank-one state in the density-matrix semantics of the game. -/
def pureState (D : Mat m) (hd : mass D = 1) : Game.State (m × m) where
  density := flatten D * (flatten D)ᴴ
  positive := posSemidef_self_mul_conjTranspose _
  trace_one := by rw [trace_mul_comm, flatten_trace, hd, Complex.ofReal_one]

variable [DecidableEq m] {X Y : Type} [Fintype X] [Fintype Y]

/-- Equality holds pointwise, so arbitrary input laws and predicates may be
applied to these probabilities. -/
theorem born_eq_mass {D : Mat m} (hd : mass D = 1) {P : X → Mat m} {Q : Y → Mat m}
    (hp : PVM P) (hq : PVM Q) (x : X) (y : Y) :
    Game.born (pureState D hd) (asPOVM hp) (asPOVM hq) x y =
      mass (P x * D * (Q y)ᵀ) := by
  let T := P x ⊗ₖ Q y
  have hs : Tᴴ = T := by
    have h : (P x ⊗ₖ Q y)ᴴ = (P x)ᴴ ⊗ₖ (Q y)ᴴ := by
      ext ⟨i,j⟩ ⟨k,l⟩
      simp [kronecker_apply, mul_comm]
    rw [hp.herm, hq.herm] at h
    exact h
  have hi : T * T = T := by
    unfold T
    rw [← mul_kronecker_mul, hp.idem, hq.idem]
  change ((flatten D * (flatten D)ᴴ * T).trace).re = _
  rw [← Complex.ofReal_re (mass (P x * D * (Q y)ᵀ)), ← flatten_trace, ← flatten_action]
  change _ = ((T * flatten D)ᴴ * (T * flatten D)).trace.re
  rw [conjTranspose_mul, hs, Matrix.mul_assoc _ T, ← Matrix.mul_assoc T T, hi,
    Matrix.mul_assoc, trace_mul_comm (flatten D), Matrix.mul_assoc]

theorem born_disagreement {D : Mat m} (hd : mass D = 1) {A Y : Mat m}
    (ha : Reflection A) (hy : Reflection Y) :
    let pa := asPOVM (proj_pvm ha)
    let pb := asPOVM (bob_pvm hy)
    let ρ := pureState D hd
    ‖A * D - D * Y‖^2 = 4 * (Game.born ρ pa pb false true +
      Game.born ρ pa pb true false) := by
  dsimp only
  rw [born_eq_mass, born_eq_mass]
  exact Disagreement.identity D ha Y


open Finset

/-- Observable obtained by reading a single bit from a projective outcome. -/
def obs (P : X → Mat m) (f : X → Bool) : Mat m :=
  ∑ x, signed (f x) (P x)

theorem obs_eval {P : X → Mat m} (hp : PVM P) (f : X → Bool) (x : X) :
    P x * obs P f = signed (f x) (P x) := by
  classical
  rw [obs, Finset.mul_sum, sum_eq_single x]
  · cases h : f x <;> simp [signed, hp.idem]
  · intro y _ hy
    cases h : f y <;> simp [signed, hp.orth x y hy.symm]
  · exact fun h => False.elim (h (mem_univ _))

private theorem by_blocks {P : X → Mat m} (hp : PVM P) {R S : Mat m}
    (h : ∀ x, P x * R = P x * S) : R = S := by
  have he := Finset.sum_congr (s₁ := univ) rfl (fun i _ => h i)
  simpa only [← Finset.sum_mul, hp.total, Matrix.one_mul] using he

theorem obs_refl {P : X → Mat m} (hp : PVM P) (f : X → Bool) :
    Reflection (obs P f) := by
  constructor
  · rw [obs, Matrix.conjTranspose_sum]
    apply Finset.sum_congr rfl
    intro i _
    cases h : f i <;> simp [signed, hp.herm]
  · apply by_blocks hp
    intro x
    rw [← Matrix.mul_assoc, obs_eval hp]
    cases h : f x <;> simp [signed, obs_eval hp, h]

theorem obs_comm {P : X → Mat m} (hp : PVM P) (f g : X → Bool) :
    obs P f * obs P g = obs P g * obs P f := by
  apply by_blocks hp
  intro x
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, obs_eval hp, obs_eval hp g]
  cases hf : f x <;> cases hg : g x <;> simp [signed, obs_eval hp, hf, hg]

theorem obs_proj {P : X → Mat m} (hp : PVM P) (f : X → Bool) (b : Bool) :
    proj (obs P f) b = ∑ x, if f x = b then P x else 0 := by
  conv_lhs =>
    rw [← Matrix.one_mul (proj _ _), ← hp.total, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  cases b <;> cases hf : f x <;>
    simp [proj, signed, Matrix.mul_smul, Matrix.mul_add, obs_eval hp, hf] <;> module

theorem bob_refl {Q : Bool → Mat m} (hq : PVM Q) : Reflection (obs Q id)ᵀ := by
  have h := obs_refl hq id
  constructor
  · exact congrArg Matrix.transpose h.herm
  · rw [← transpose_mul, h.sq, transpose_one]

theorem bob_proj {Q : Bool → Mat m} (hq : PVM Q) (b : Bool) :
    bob (obs Q id)ᵀ b = Q b := by
  have h : proj (obs Q id) b = Q b := by simp [obs_proj hq]
  rw [← h]
  cases b <;> simp [proj, bob, signed]

def asUnit {R : Mat m} (h : Reflection R) : Matrix.unitaryGroup m ℂ :=
  ⟨R, by
    change Rᴴ * R = 1 ∧ R * Rᴴ = 1
    rw [h.herm]
    exact ⟨h.sq, h.sq⟩⟩

def bobUnit {Q : Bool → Mat m} (hq : PVM Q) := asUnit (bob_refl hq)

variable {k : ℕ}

/-- Illegal outputs are reassigned to the fixed fallback a₀. -/
def repair (r : Bool) (a₀ a : Fin k → Bool) : Fin k → Bool :=
  if Game.parity a = r then a else a₀

def alice {P : (Fin k → Bool) → Mat m} (hp : PVM P) (r : Bool) (a₀ : Fin k → Bool)
    (i : Fin k) : Matrix.unitaryGroup m ℂ :=
  asUnit (obs_refl hp (fun a => repair r a₀ a i))

theorem obs_product {P : X → Mat m} (hp : PVM P) (f : X → Fin k → Bool) (x : X) :
    P x * Measurement.product (fun i => obs P (fun a => f a i)) =
      signed (Measurement.parity (f x)) (P x) := by
  induction k with
  | zero => simp [Measurement.product, Measurement.parity, signed]
  | succ k ih =>
    rw [Measurement.product, ← Matrix.mul_assoc, obs_eval hp, Measurement.parity]
    have ht := ih (fun a i => f a i.succ)
    cases hf : f x 0 <;> cases hf' : Measurement.parity (fun i : Fin k => f x i.succ) <;>
      simp [signed, ht, hf']


theorem obs_born {P : X → Mat m} (hp : PVM P) {Q : Bool → Mat m} (hq : PVM Q)
    (ρ : Game.State (m × m)) (f : X → Bool) (b c : Bool) :
    Game.born ρ (asPOVM (proj_pvm (obs_refl hp f))) (asPOVM (bob_pvm (bob_refl hq))) b c =
      ∑ x, if f x = b then Game.born ρ (asPOVM hp) (asPOVM hq) x c else 0 := by
  have h : proj (obs P f) b ⊗ₖ bob (obs Q id)ᵀ c =
      ∑ x, if f x = b then (P x ⊗ₖ Q c) else 0 := by
    rw [obs_proj hp, bob_proj hq]
    ext ⟨i,j⟩ ⟨l,u⟩
    rw [kronecker_apply, Matrix.sum_apply, Finset.sum_mul, Matrix.sum_apply]
    exact sum_congr rfl fun x _ => by split <;> simp [kronecker_apply]
  change (ρ.density * (proj (obs P f) b ⊗ₖ bob (obs Q id)ᵀ c)).trace.re = _
  rw [h, Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
  apply sum_congr rfl
  intro x _
  by_cases he : f x = b
  · simp only [if_pos he]
    rfl
  · simp [he]

theorem legal_exists (kpos : 0 < k) (r : Bool) :
    ∃ a₀ : Fin k → Bool, Game.parity a₀ = r := by
  let a₀ := fun i : Fin k => if i = ⟨0,kpos⟩ then r else false
  refine ⟨a₀, ?_⟩
  unfold Game.parity
  have h : (∑ i, (a₀ i).toNat) = r.toNat := by
    rw [sum_eq_single (⟨0,kpos⟩ : Fin k)]
    · simp [a₀]
    · intro i _ hi
      simp [a₀, hi]
    · simp
  rw [h]
  cases r <;> decide

/-- Pointwise bridge from a legal-answer repair of arbitrary projective
row measurements to the hypotheses used by the Schmidt cut and telescoping.
No lower bound on individual question probabilities is required. -/
theorem row_reflections {P : (Fin k → Bool) → Mat m} (hp : PVM P)
    {Q : Bool → Mat m} (hq : PVM Q) {D : Mat m} (hd : mass D = 1)
    (r : Bool) (a₀ : Fin k → Bool) (h₀ : Game.parity a₀ = r) :
    (∀ i, alice hp r a₀ i * alice hp r a₀ i = 1) ∧
    (bobUnit hq * bobUnit hq = 1) ∧
    (∀ i j, alice hp r a₀ i * alice hp r a₀ j = alice hp r a₀ j * alice hp r a₀ i) ∧
    Measurement.product (fun i => (alice hp r a₀ i).val) = signed r 1 ∧
    ∀ i, Disagreement.loss D (alice hp r a₀ i).val (bobUnit hq).val ≤
      1 - Game.win (pureState D hd) (asPOVM hp) (asPOVM hq)
        (fun a b => (Game.parity a == r) && (a i == b)) := by
  refine ⟨fun i => Subtype.ext (obs_refl hp (fun a => repair r a₀ a i)).sq,
    Subtype.ext (bob_refl hq).sq,
    fun i j => Subtype.ext (obs_comm hp (fun a => repair r a₀ a i)
      (fun a => repair r a₀ a j)), ?_, ?_⟩
  · apply by_blocks hp
    intro a
    change P a * Measurement.product (fun i => obs P (fun x => repair r a₀ x i)) = _
    have hr : Game.parity (repair r a₀ a) = r := by
      unfold repair
      split
      · assumption
      · exact h₀
    rw [obs_product hp (repair r a₀), ← Game.parity_eq, hr]
    cases r <;> simp [signed]
  · intro i
    let f := fun a => repair r a₀ a i
    let ρ := pureState D hd
    let p := Game.born ρ (asPOVM hp) (asPOVM hq)
    have he : Disagreement.loss D (alice hp r a₀ i).val (bobUnit hq).val =
        (∑ a, if f a = false then p a true else 0) +
        (∑ a, if f a = true then p a false else 0) := by
      unfold p ρ
      rw [← obs_born hp hq _ f, ← obs_born hp hq _ f, born_eq_mass, born_eq_mass]
      rfl
    rw [he, le_sub_iff_add_le, ← Game.born_total ρ (asPOVM hp) (asPOVM hq)]
    unfold Game.win
    rw [← sum_add_distrib, ← sum_add_distrib]
    apply sum_le_sum
    intro a _
    have hp0 : 0 ≤ p a false := Game.born_nonneg _ _ _ _ _
    have hp1 : 0 ≤ p a true := Game.born_nonneg _ _ _ _ _
    change _ + (∑ b : Bool, if (Game.parity a == r && a i == b) = true then p a b else 0)
      ≤ ∑ b : Bool, p a b
    by_cases ha : Game.parity a = r
    · have hf : f a = a i := by simp [f, repair, ha]
      cases hi : a i <;> simp [Fintype.sum_bool, ha, hf, hi, add_comm]
    · have hne : (Game.parity a == r) = false := by simp [ha]
      cases hf : f a <;> simp [Fintype.sum_bool, hne, hp0, hp1]

end LinearTest.BornSchmidt
