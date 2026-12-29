import LinearTest.NestedGate

/-!
# Honest valuation circuits with a common inner scale (P C.2 and E 4.2)

First fill all slots from arbitrary nonzero rational witnesses on the outer
period. The bounds on the physical values are obtained *after* filling the
slots. One rational choice of the scale works for every designated register,
every outer pair and every slot simultaneously.
-/

noncomputable section
namespace LinearTest.NestedGate

open Registers Valuation

variable {M : ℕ}

def fill (B : Reports M) (V : ℚˣ) (X : Charts M ℚˣ) (p : Pair M) : Slot → ℚ
  | .id => 1
  | .two => 2
  | .half => (2 : ℚ)⁻¹
  | .four => 2 * 2
  | .quarter => (2 : ℚ)⁻¹ * (2 : ℚ)⁻¹
  | .v => V
  | .vi => (V : ℚ)⁻¹
  | .vsq => (V : ℚ) * V
  | .visq => (V : ℚ)⁻¹ * (V : ℚ)⁻¹
  | .x => X.x p.1
  | .y => X.y p.2
  | .s => X.s (p.1 + p.2)
  | .w => X.x (p.1 + 1)
  | .xi => (X.x p.1 : ℚ)⁻¹
  | .yi => (X.y p.2 : ℚ)⁻¹
  | .si => (X.s (p.1 + p.2) : ℚ)⁻¹
  | .wi => (X.x (p.1 + 1) : ℚ)⁻¹
  | .xy => (X.x p.1 : ℚ) * X.y p.2
  | .sum => (X.x p.1 : ℚ) * X.y p.2 * (2 : ℚ) ^ (-(B.sum p).1)
  | .step => (X.x p.1 : ℚ) * (2 : ℚ) ^ (-(B.step p.1).1)

variable {B : Reports M} {V : ℚˣ} {X : Charts M ℚˣ} {p : Pair M}

theorem fill_solves (hs : InRange (B.sum p)) (ht : InRange (B.step p.1))
    (h : DecodedRows B V X p) :
    Solves (circuit (B.sum p) (B.step p.1)) (fill B V X p) := by
  let f := fill B V X p
  have op (c : ℤ × ℤ) (hc : InRange c) :
      f (factor c) = (2 : ℚ) ^ (-c.1) ∧ f (power c) = (V : ℚ) ^ c.2 :=
    operands (f := f) hc rfl (by norm_num [f, fill]) (by norm_num [f, fill]) rfl rfl
      (mul_inv_cancel₀ V.ne_zero) rfl rfl
  obtain ⟨hs₁,hs₂⟩ := op _ hs
  obtain ⟨ht₁,ht₂⟩ := op _ ht
  have hsum := congrArg Units.val h.1.symm
  have hstep := congrArg Units.val h.2.symm
  have htwo : (Valuation.two : ℚ) = 2 := rfl
  simp only [Units.val_mul, Units.val_zpow_eq_zpow_val, htwo] at hsum hstep
  change Solves _ f
  simp [Solves, circuit, Holds, hs₁, hs₂, ht₁, ht₂, -zpow_neg]
  refine ⟨rfl, by norm_num [f, fill], by norm_num [f, fill], rfl, rfl,
    mul_inv_cancel₀ V.ne_zero, rfl, rfl, mul_inv_cancel₀ (X.x p.1).ne_zero,
    mul_inv_cancel₀ (X.y p.2).ne_zero, mul_inv_cancel₀ (X.s (p.1 + p.2)).ne_zero,
    mul_inv_cancel₀ (X.x (p.1 + 1)).ne_zero, rfl, rfl, hsum, rfl, hstep⟩

def encoded (B : Reports M) (V : ℚˣ) (X : Charts M ℚˣ) (a : ℚ) (p : Pair M) : Physical :=
  encode (circuit (B.sum p) (B.step p.1)) (fill B V X p) a

def shared_encoded (B : Reports M) (V : ℚˣ) (X : Charts M ℚˣ) (a : ℚ) :
    Shared (encoded B V X a) where
  d := 2 - a * a
  V := (2 - a * a) * (V : ℚ)
  X := ⟨fun n => (2 - a * a) * (X.x n : ℚ), fun n => (2 - a * a) * (X.y n : ℚ),
    fun n => (2 - a * a) * (X.s n : ℚ)⟩
  scale _ := rfl
  v _ := rfl
  x _ := rfl
  y _ := rfl
  s _ := rfl
  w _ := rfl

theorem valid_encoded (hs : InRange (B.sum p)) (ht : InRange (B.step p.1))
    (h : DecodedRows B V X p) (a : ℚ) : Valid B (encoded B V X a) p :=
  ⟨hs, ht, encode_solves (fill_solves hs ht h) a⟩

theorem decode_encoded (B : Reports M) (V : ℚˣ) (X : Charts M ℚˣ) (a : ℚ) (p : Pair M) :
    decode (encoded B V X a p) = fill B V X p := decode_encode _ _ _

private theorem abs_encoded {a : ℚ} (ha : 0 < a) (ha2 : a ≤ 2)
    (hd : 0 < 2 - a * a) (hd1 : 2 - a * a < 1)
    (hb : ∀ i, |(2 - a * a) * fill B V X p i| ≤ 1) :
    ∀ w, |encoded B V X a p w| ≤ 2 := by
  intro w
  cases w with
  | unit => norm_num [encoded, encode]
  | two => norm_num [encoded, encode]
  | root => simpa only [encoded, encode, abs_of_pos ha] using ha2
  | square =>
    simp only [encoded, encode, abs_of_pos (mul_pos ha ha)]
    linarith
  | scale =>
    simp only [encoded, encode, abs_of_pos hd]
    linarith
  | old i => exact (hb i).trans (by norm_num)
  | product k =>
    exact (aux_bound hd hd1 hb ((circuit (B.sum p) (B.step p.1)).get k)).trans (by norm_num)

variable [NeZero M]

/-- One choice of the scale, independent of the register and outer root.
The bound two covers even the unscaled part of the header. -/
theorem uniform_lift {I : Type} [Fintype I] {B : I → Reports M} {V : I → ℚˣ}
    {X : I → Charts M ℚˣ} (hr : ∀ i p, InRange ((B i).sum p) ∧ InRange ((B i).step p.1))
    (hw : ∀ i p, DecodedRows (B i) (V i) (X i) p) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ℚ, 0 < a ∧ a ≤ 2 ∧ 0 < 2 - a*a ∧ 2 - a*a < 1 ∧
      ((2 - a*a : ℚ) : ℝ) < ε ∧ ∀ i,
        Nonempty (Shared (encoded (B i) (V i) (X i) a)) ∧
        (∀ p, Valid (B i) (encoded (B i) (V i) (X i) a) p) ∧
        (∀ p w, |encoded (B i) (V i) (X i) a p w| ≤ 2) := by
  let f := fun z : I × Pair M × Slot => fill (B z.1) (V z.1) (X z.1) z.2.1 z.2.2
  obtain ⟨a,ha,ha2,hd,hd1,hdε,hb⟩ := shrink f hε
  exact ⟨a,ha,ha2,hd,hd1,hdε, fun i =>
    ⟨⟨shared_encoded _ _ _ _⟩,
      fun p => valid_encoded (hr i p).1 (hr i p).2 (hw i p) a,
      fun p => abs_encoded ha ha2 hd hd1 (fun slot => hb (i,p,slot))⟩⟩

/-- Honest lifts and exact reports generate the witnesses for
`uniform_lift` by the integer-exponent construction of C.1. -/
theorem honest_rows {i d : Charts M ℝ} {wi wd : ℝ} {k : ℤ}
    (hwi : Frequency M wi) (hwd : Frequency M wd) (hd : wd ≠ 0)
    (hi : Honest wi i) (hj : Honest wd d) (hk : wi / wd = (k : ℝ))
    (hs : ∀ p, SumAccurate B i d p) (ht : ∀ n, StepAccurate B i d wi wd n) :
    ∃ X : Charts M ℚˣ, ∀ p, DecodedRows B (Valuation.two ^ k) X p := by
  obtain ⟨X,hx,hy⟩ := Valuation.completeness hwi hwd hd hi hj hk
  refine ⟨X, fun p => ?_⟩
  obtain ⟨a,b,ha,hb,hsum⟩ := hx p
  obtain ⟨c,e,hc,he,hstep⟩ := hy p.1
  have ea : a = (B.sum p).1 := Int.cast_injective (ha.symm.trans (hs p).1)
  have eb : b = (B.sum p).2 := Int.cast_injective (hb.symm.trans (hs p).2)
  have ec : c = (B.step p.1).1 := Int.cast_injective (hc.symm.trans (ht p.1).1)
  have ee : e = (B.step p.1).2 := Int.cast_injective (he.symm.trans (ht p.1).2)
  rw [ea, eb] at hsum
  rw [ec, ee] at hstep
  exact ⟨hsum,hstep⟩

variable {I : Type} [Fintype I] {B : I → Reports M} {wi : I → ℝ} {wd : ℝ}
  {A : I → Charts M ℝ} {d : Charts M ℝ}

/-- Simultaneous honest physical solutions on all active branches,
without assuming a valuation witness in the input. -/
theorem honest_circuits
    (hwi : ∀ i, Frequency M (wi i)) (hwd : Frequency M wd) (hd : wd ≠ 0)
    (hi : ∀ i, Honest (wi i) (A i)) (hj : Honest wd d)
    (hk : ∀ i, ∃ k : ℤ, wi i / wd = (k : ℝ))
    (hs : ∀ i p, SumAccurate (B i) (A i) d p)
    (ht : ∀ i n, StepAccurate (B i) (A i) d (wi i) wd n)
    (hr : ∀ i p, InRange ((B i).sum p) ∧ InRange ((B i).step p.1))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (a : ℚ) (k : I → ℤ) (X : I → Charts M ℚˣ), 0 < a ∧ a ≤ 2 ∧
      0 < 2 - a*a ∧ 2 - a*a < 1 ∧ ((2 - a*a : ℚ) : ℝ) < ε ∧ ∀ i,
      wi i / wd = (k i : ℝ) ∧
      let r := encoded (B i) (Valuation.two ^ k i) (X i) a
      Nonempty (Shared r) ∧ (∀ p, Valid (B i) r p) ∧ (∀ p w, |r p w| ≤ 2) := by
  choose k he using hk
  choose X hX using fun i => honest_rows (hwi i) hwd hd (hi i) hj (he i) (hs i) (ht i)
  obtain ⟨a,ha,ha2,hδ,hδ1,hδε,hw⟩ :=
    uniform_lift (V := fun i => Valuation.two ^ k i) (X := X) hr hX hε
  exact ⟨a,k,X,ha,ha2,hδ,hδ1,hδε,fun i => ⟨he i,hw i⟩⟩

end LinearTest.NestedGate
