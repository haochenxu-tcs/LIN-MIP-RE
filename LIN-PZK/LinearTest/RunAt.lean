import LinearTest.RunCount

/-! # Soundness at one fixed external base
No averaging over base points is needed. Both offsets stay uniform
and independent. The same polynomial and threshold work for every
language, input, internal period and base.
-/
namespace LinearTest.Run
open Finset Arithmetic Reduction
open scoped BigOperators

abbrev AtRoot (L M : ℕ) := Run.Pair L × Root M M × Root M M
variable {k M L : ℕ} [NeZero M] [NeZero L] {H : PolyGate.Poly k}
    (D : Tables H L M) (E : ℕ) (s : ZMod L) {ξ : ℝ}

def acceptAt (z : AtRoot L M) : Bool :=
  allB [outer D z.2.1,decide (∀ i, inside D i z.2.1.1 z.2.2 = true),
    outside D E s (z.1,z.2.1.2)]

def rejectedAt := (univ.filter (fun z => acceptAt D E s z = false)).card

omit [NeZero L] in
theorem at_base (z : AtRoot L M) : acceptAt D E s z = accept D E ((s,z.1),z.2) := rfl

theorem frequencyAt :
    rate (acceptAt D E s) = (rejectedAt D E s : ℝ) / (L^2 * (M : ℝ)^8) := by
  rw [rate_count]
  unfold rejectedAt
  congr 1
  simp only [AtRoot,Root,Run.Pair,Fintype.card_prod,ZMod.card,Nat.cast_mul]
  ring

theorem outer_at (h : rate (acceptAt D E s) ≤ ξ) : rate (outer D) ≤ ξ := by
  refine proj_left (proj_right h (fun p => outer D p.1) ?_) _ ?_
  · intro x y he
    exact allB_spec he (by simp)
  · exact fun _ _ he => he

theorem inside_at (h : rate (acceptAt D E s) ≤ ξ) (i : PolyGate.Wire H) :
    (𝔼 z, rate (inside D i z)) ≤ ξ := by
  have hb := subrate (d := fun z => inside D i z.2.1.1 z.2.2) h (by
    intro z he
    have ha : decide (∀ j, inside D j z.2.1.1 z.2.2 = true) = true := allB_spec he (by simp)
    exact of_decide_eq_true ha i)
  simpa only [rate,mean_pair,Fintype.expect_const] using hb

theorem outside_at (h : rate (acceptAt D E s) ≤ ξ) : rate (outside D E s) ≤ ξ := by
  have hb := subrate (d := fun z => outside D E s (z.1,z.2.1.2)) h (by
    intro z he
    exact allB_spec he (by simp))
  simpa only [rate,mean_pair,Fintype.expect_const] using hb

theorem measurementsAt (h : rate (acceptAt D E s) ≤ ξ) (hs : ξ < 1) :
    Measurements H 1 L E ξ (fun i => (D.P i).read) := by
  obtain ⟨hw,hu,hg⟩ := check_tests (M := M) (α := Reg H) (ξ := ξ) .unit
    D.P (Circuit H) D.Q (outer_at D E s h) hs
  exact ⟨(rate_nn _).trans h,hw,hu,hg,
    fun i => inner_rates (D.inner i) (inside_at D E s h i),
    measured_external (D.ext.atBase s) (D.P .scale).W (D.P (.old (PolyGate.code H))).W E
      (outside_at D E s h)⟩

theorem decodeAt (hL : 1 < L) (hE : E < L) (h : rate (acceptAt D E s) ≤ 1 / 10^22) :
    ∃ y, PolyGate.eval H E 0 y = 0 :=
  (measurementsAt D E s h (by norm_num)).decode hL hE (by norm_num) (by norm_num)

theorem count_at (hL : 1 < L) (hE : E < L)
    (h : 10^22 * rejectedAt D E s ≤ L^2 * M^8) : ∃ y, PolyGate.eval H E 0 y = 0 := by
  refine decodeAt D E s hL hE ?_
  have hm : 0 < (M : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M))
  have hl : 0 < (L : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne L))
  rw [frequencyAt,div_le_div_iff₀ (by positivity) (by norm_num),one_mul,mul_comm]
  exact_mod_cast h

omit [NeZero M] [NeZero L] in
theorem halting_at :
    ∃ k, ∃ H : PolyGate.Poly k, ∀ E L : ℕ, ∀ [NeZero L], 1 < L → E < L →
      ∀ (M : ℕ) [NeZero M] (D : Tables H L M) (s : ZMod L),
        rate (acceptAt D E s) ≤ 1 / 10^22 → ((decodeProgram E).eval 0).Dom := by
  obtain ⟨k,H,hH⟩ := DPRM.fixed_polynomial
  refine ⟨k,H,?_⟩
  intro E L _ hL hE M _ D s h
  exact ((endpoint_zero (decodeProgram E)).symm.trans (hH E 0)).mpr
    (decodeAt D E s hL hE h)

omit [NeZero M] [NeZero L] in
theorem re_at :
    ∃ k, ∃ H : PolyGate.Poly k, ∀ A : List Bool → Prop, REPred A →
    ∃ (e B : List Bool → ℕ) (K : ℕ), Primrec e ∧ Primrec B ∧
      (∀ x, 0 < e x ∧ B x = 2 ^ ((e x).log2 + 1) ∧ 1 < B x ∧ e x < B x ∧
        (B x).log2 ≤ K + 60 * x.length) ∧
      ∀ (x : List Bool) [NeZero (B x)] (M : ℕ) [NeZero M] (D : Tables H (B x) M)
        (s : ZMod (B x)), rate (acceptAt D (e x) s) ≤ 1 / 10^22 → A x := by
  obtain ⟨k,H,hH⟩ := halting_at
  refine ⟨k,H,fun A hA => ?_⟩
  obtain ⟨e,B,K,he,hB,hb,hA'⟩ := input_numbers hA
  have hb' (x : List Bool) := (hb x).2.2.2
  refine ⟨e,B,K,he,hB,fun x => ⟨(hb x).1,(hb x).2.1,(hb' x).1,(hb' x).2.1,
    (hb' x).2.2.2.2.1⟩,?_⟩
  intro x _ M _ D s h
  exact ((hA' x 0).symm.trans (endpoint_zero _)).mpr
    (hH (e x) (B x) (hb' x).1 (hb' x).2.1 M D s h)

end LinearTest.Run
