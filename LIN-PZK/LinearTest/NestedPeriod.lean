import LinearTest.NestedLift

/-!
# A common period for honest inner circuits

The family of all physical wire values at the initial outer period is finite.
A multiple of that period clears every corresponding frequency. Pullback of
the physical circuits preserves validity, the required shared entries, and the
shifted entry X(n+1).
-/

noncomputable section
namespace LinearTest.NestedGate

open Registers Valuation

variable {L M : ℕ} {I : Type} [Fintype I]

theorem frequency_of_den {q : ℚ} (hq : q.den ∣ L) : Frequency L (q : ℝ) := by
  obtain ⟨m,rfl⟩ := hq
  refine ⟨(m : ℤ) * q.num, ?_⟩
  have hn : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_ne_zero
  rw [Rat.cast_def, Nat.cast_mul, mul_comm (q.den : ℝ), mul_assoc, mul_div_cancel₀ _ hn,
    Int.cast_mul, Int.cast_natCast]

/-- A positive multiple of any prescribed base period clearing a finite
family of rational frequencies. -/
theorem finite_period (hM : 0 < M) (q : I → ℚ) :
    ∃ L : ℕ, 0 < L ∧ M ∣ L ∧ ∀ i, Frequency L (q i : ℝ) := by
  let t := ∏ i, (q i).den
  have ht : 0 < t := Finset.prod_pos (fun i _ => (q i).den_pos)
  refine ⟨M * t, Nat.mul_pos hM ht, dvd_mul_right _ _, fun i => frequency_of_den ?_⟩
  exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun j => (q j).den) (Finset.mem_univ i)) _

def project (h : M ∣ L) : ZMod L →+* ZMod M := ZMod.castHom h (ZMod M)

def pairMap (h : M ∣ L) (p : Pair L) : Pair M := (project h p.1, project h p.2)

def pullReports (h : M ∣ L) (B : Reports M) : Reports L :=
  ⟨B.sum ∘ pairMap h, B.step ∘ project h⟩

def pullShared (h : M ∣ L) {r : Pair M → Physical} (hr : Shared r) :
    Shared (r ∘ pairMap h) where
  d := hr.d
  V := hr.V
  X := ⟨hr.X.x ∘ project h, hr.X.y ∘ project h, hr.X.s ∘ project h⟩
  scale p := hr.scale (pairMap h p)
  v p := hr.v (pairMap h p)
  x p := hr.x (pairMap h p)
  y p := hr.y (pairMap h p)
  s p := by
    simp only [Function.comp_apply, hr.s, map_add, pairMap]
  w p := by
    simp only [Function.comp_apply, hr.w, map_add, map_one, pairMap]

theorem pullValid (h : M ∣ L) {B : Reports M} {r : Pair M → Physical}
    (hv : ∀ p, Valid B r p) (p : Pair L) :
    Valid (pullReports h B) (r ∘ pairMap h) p := hv (pairMap h p)

variable [NeZero M]

/-- All the physical frequencies use the same inner unit 1/1024. -/
theorem physical_period (r : I → Pair M → Physical) :
    ∃ L : ℕ, 0 < L ∧ 1024 ∣ L ∧ M ∣ L ∧
      ∀ i p w, Frequency L ((r i p w : ℝ) / 1024) := by
  let f := fun z : I × Pair M × Wire Slot N => r z.1 z.2.1 z.2.2 / 1024
  obtain ⟨L,hL,hm,hf⟩ :=
    finite_period (M := 1024 * M) (Nat.mul_pos (by decide) (Nat.pos_of_ne_zero (NeZero.ne M))) f
  refine ⟨L,hL,(dvd_mul_right _ _).trans hm,(dvd_mul_left _ _).trans hm, fun i p w => ?_⟩
  simpa only [f, Rat.cast_div, Rat.cast_ofNat] using hf (i,p,w)

variable {B : I → Reports M} {wi : I → ℝ} {wd : ℝ}
  {A : I → Charts M ℝ} {d : Charts M ℝ}

/-- Simultaneous honest bounded solutions after pulling back to a period
clearing all their frequencies. No rational valuation tables, bounds on
their magnitudes, or a common scale are assumed. -/
theorem honest_common_period
    (hwi : ∀ i, Frequency M (wi i)) (hwd : Frequency M wd) (hd : wd ≠ 0)
    (hi : ∀ i, Honest (wi i) (A i)) (hj : Honest wd d)
    (hk : ∀ i, ∃ k : ℤ, wi i / wd = (k : ℝ))
    (hs : ∀ i p, SumAccurate (B i) (A i) d p)
    (ht : ∀ i n, StepAccurate (B i) (A i) d (wi i) wd n)
    (hr : ∀ i p, InRange ((B i).sum p) ∧ InRange ((B i).step p.1))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℕ, 0 < L ∧ 1024 ∣ L ∧
      ∃ (h : M ∣ L) (a : ℚ) (k : I → ℤ) (X : I → Charts M ℚˣ), 0 < a ∧ a ≤ 2 ∧
      0 < 2 - a*a ∧ 2 - a*a < 1 ∧ ((2 - a*a : ℚ) : ℝ) < ε ∧ ∀ i,
      wi i / wd = (k i : ℝ) ∧
      let r := encoded (B i) (Valuation.two ^ k i) (X i) a ∘ pairMap h
      Nonempty (Shared r) ∧ (∀ p, Valid (pullReports h (B i)) r p) ∧
      (∀ p w, |r p w| ≤ 2) ∧ (∀ p w, Frequency L ((r p w : ℝ) / 1024)) := by
  obtain ⟨a,k,X,ha,ha2,hδ,hδ1,hδε,hx⟩ :=
    honest_circuits hwi hwd hd hi hj hk hs ht hr hε
  let r := fun i => encoded (B i) (Valuation.two ^ k i) (X i) a
  obtain ⟨L,hL,hu,h,hf⟩ := physical_period r
  refine ⟨L,hL,hu,h,a,k,X,ha,ha2,hδ,hδ1,hδε,fun i => ?_⟩
  obtain ⟨he,⟨hshared⟩,hv,hb⟩ := hx i
  exact ⟨he,⟨pullShared h hshared⟩,pullValid h hv,fun p => hb (pairMap h p),
    fun p => hf i (pairMap h p)⟩

end LinearTest.NestedGate
