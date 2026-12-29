import LinearTest.Marker
import LinearTest.Signal
import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.OrderOfElement

/-!
# The actual SL₂ marker

Specialize the finite gluing theorem to a finite phase group with an element
of order p and the determinant-one marker matrices of §2.2. The common group
is the additive cyclic group of order p times the square roots of unity.
-/

noncomputable section
namespace LinearTest.MarkerSL
open Matrix Function Multiplicative Marker
open scoped Matrix MatrixGroups

variable {p : ℕ} [Fact p.Prime] {A : Type*} [Group A]

abbrev Signs (p : ℕ) := rootsOfUnity 2 (ZMod p)
abbrev Shared (p : ℕ) := Multiplicative (ZMod p) × Signs p

def eps (s : Signs p) : ZMod p := s.val.val

theorem eps_sq (s : Signs p) : eps s * eps s = 1 := by
  rw [← sq]
  exact (mem_rootsOfUnity' 2 s.val).mp s.property

theorem eps_ne (s : Signs p) : eps s ≠ 0 := s.val.ne_zero

omit [Fact p.Prime] in
theorem eps_mul (s t : Signs p) : eps (s * t) = eps s * eps t := rfl

omit [Fact p.Prime] in
theorem eps_inj : Injective (eps (p := p)) :=
  fun _ _ h => Subtype.ext (Units.ext h)

def minus (p : ℕ) [Fact p.Prime] : Signs p := ⟨-1, by rw [mem_rootsOfUnity]; simp⟩

theorem eps_minus : eps (minus p) = -1 := rfl

def pin (p : ℕ) [Fact p.Prime] : Shared p := (1, minus p)
def phase (p : ℕ) [Fact p.Prime] : Shared p := (ofAdd 1, 1)

theorem pin_ne (hp : (2 : ZMod p) ≠ 0) : pin p ≠ 1 := by
  intro h
  have he : (-1 : ZMod p) = 1 := congrArg (fun a : Shared p => eps a.2) h
  exact hp (one_add_one_eq_two.symm.trans (eq_neg_iff_add_eq_zero.mp he.symm))

theorem pin_sq : pin p * pin p = 1 := by
  apply Prod.ext
  · exact one_mul _
  · apply eps_inj
    exact eps_sq _

/-- Embed the shared cyclic factors into the phase group times the sign group. -/
def intoPhase (y : A) (hy : orderOf y = p) : Shared p →* (A × Signs p) where
  toFun a := (y ^ a.1.toAdd.val, a.2)
  map_one' := by
    apply Prod.ext
    · change y ^ (0 : ZMod p).val = 1
      rw [ZMod.val_zero, pow_zero]
    · rfl
  map_mul' := by
    rintro ⟨a,s⟩ ⟨b,t⟩
    apply Prod.ext
    · change y ^ (a.toAdd + b.toAdd).val = y ^ a.toAdd.val * y ^ b.toAdd.val
      rw [ZMod.val_add, ← pow_add]
      simpa only [hy] using pow_mod_orderOf y (a.toAdd.val + b.toAdd.val)
    · rfl

theorem intoPhase_inj (y : A) (hy : orderOf y = p) : Injective (intoPhase y hy) := by
  rintro ⟨a,s⟩ ⟨b,t⟩ h
  apply Prod.ext
  · apply Multiplicative.toAdd.injective
    apply ZMod.val_injective
    have ha : a.toAdd.val < orderOf y := hy.symm ▸ ZMod.val_lt _
    have hb : b.toAdd.val < orderOf y := hy.symm ▸ ZMod.val_lt _
    exact pow_injOn_Iio_orderOf ha hb (congrArg Prod.fst h)
  · exact congrArg (fun x : A × Signs p => x.2) h

theorem phase_phase (y : A) (hy : orderOf y = p) : intoPhase y hy (phase p) = (y,1) := by
  change (y ^ (1 : ZMod p).val, (1 : Signs p)) = _
  rw [ZMod.val_one, pow_one]

theorem phase_pin (y : A) (hy : orderOf y = p) : intoPhase y hy (pin p) = (1, minus p) := by
  change (y ^ (0 : ZMod p).val, minus p) = _
  rw [ZMod.val_zero, pow_zero]

/-- The matrix with diagonal sign s and upper-right entry s times the parameter. -/
def intoSL (p : ℕ) [Fact p.Prime] : Shared p →* SL(2,ZMod p) where
  toFun a := ⟨!![eps a.2, eps a.2 * a.1.toAdd; 0, eps a.2], by
    simp [det_fin_two, eps_sq]⟩
  map_one' := by
    apply SpecialLinearGroup.ext
    intro i j
    change !![(1 : ZMod p), 1 * 0; 0, 1] i j = (1 : Matrix _ _ (ZMod p)) i j
    fin_cases i <;> fin_cases j <;> simp
  map_mul' := by
    rintro ⟨a,s⟩ ⟨b,t⟩
    apply SpecialLinearGroup.ext
    intro i j
    change !![eps (s*t), eps (s*t) * (a.toAdd + b.toAdd); 0, eps (s*t)] i j =
      (!![eps s, eps s * a.toAdd; 0, eps s] * !![eps t, eps t * b.toAdd; 0, eps t]) i j
    fin_cases i <;> fin_cases j <;>
      simp [eps_mul, Matrix.mul_apply, Fin.sum_univ_two]
    ring

theorem intoSL_inj : Injective (intoSL p) := by
  rintro ⟨a,s⟩ ⟨b,t⟩ h
  have he : eps s = eps t := congrArg (fun M : SL(2,ZMod p) => M.val 0 0) h
  have ht := eps_inj he
  subst t
  have hu : eps s * a.toAdd = eps s * b.toAdd :=
    congrArg (fun M : SL(2,ZMod p) => M.val 0 1) h
  exact Prod.ext (Multiplicative.toAdd.injective (mul_left_cancel₀ (eps_ne s) hu)) rfl

theorem sl_phase : intoSL p (phase p) = Signal.upper (ZMod p) := by
  apply SpecialLinearGroup.ext
  intro i j
  change !![(1 : ZMod p), 1 * 1; 0, 1] i j = !![1, 1; 0, 1] i j
  simp

theorem sl_pin : intoSL p (pin p) = Signal.center (ZMod p) := by
  apply SpecialLinearGroup.ext
  intro i j
  change !![(-1 : ZMod p), -1 * 0; 0, -1] i j = !![-1, 0; 0, -1] i j
  simp

theorem central_pin (M : SL(2,ZMod p)) : M * intoSL p (pin p) = intoSL p (pin p) * M := by
  rw [sl_pin]
  apply SpecialLinearGroup.ext
  intro i j
  change (M.val * (Signal.center (ZMod p)).val) i j =
    ((Signal.center (ZMod p)).val * M.val) i j
  fin_cases i <;> fin_cases j <;> simp [Signal.center, Matrix.mul_apply, Fin.sum_univ_two]

/-- A phase element of exact order p in any finite group embeds into the
same finite signed representation as the marker table. It is identified with
the upper transvection, while -I₂ acts as minus the identity. -/
theorem glue [Fintype A] (hp : (2 : ZMod p) ≠ 0) (y : A) (hy : orderOf y = p)
    {K : Type*} [Field K] (hK : (2 : K) ≠ 0) :
    ∃ (P : Pairing ((A × Signs p) × SL(2,ZMod p)))
      (u : A →* P.Central) (v : SL(2,ZMod p) →* P.Central),
      Finite P.Central ∧ Finite P.Index ∧ Nonempty P.Index ∧
      Injective ((P.signed K).comp u) ∧ Injective ((P.signed K).comp v) ∧
      u y = v (Signal.upper (ZMod p)) ∧
      (∀ x, P.signed K (v (Signal.center (ZMod p))) x = -x) ∧
      ∀ s, ∃ e : Equiv.Perm P.Index, ∀ i, ∃ c : K, (c = 1 ∨ c = -1) ∧
        ∀ w, P.signed K s w i = c * w (e i) := by
  classical
  have hA : ∀ a, a * intoPhase y hy (pin p) = intoPhase y hy (pin p) * a := by
    rintro ⟨a,s⟩
    rw [phase_pin]
    exact Prod.ext (show a * 1 = 1 * a by simp) (mul_comm s (minus p))
  obtain ⟨P,U,v,hC,hI,hN,hU,hv,he,hneg,hperm⟩ := finite_marker hK (intoPhase y hy)
    (intoSL p) (intoPhase_inj y hy) intoSL_inj (pin p) (pin_ne hp) pin_sq hA central_pin
  let i : A →* (A × Signs p) := {
    toFun := fun a => (a,1)
    map_one' := rfl
    map_mul' := by intros; simp }
  have hi : Injective i := fun _ _ h => congrArg (fun x : A × Signs p => x.1) h
  refine ⟨P,U.comp i,v,hC,hI,hN,hU.comp hi,hv,?_,?_,hperm⟩
  · change U (y,1) = v _
    rw [← phase_phase y hy, he, sl_phase]
  · rw [← sl_pin, ← he]
    exact hneg

end LinearTest.MarkerSL
