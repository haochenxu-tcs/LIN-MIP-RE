import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Positivity

/-! From a vanishing approximation for every sequence of port names to
a simultaneous approximation at all sampled slots. Only the names seen
at the current stage are maximized over. Neither the spaces of possible
approximants nor the full port alphabets have to be compact or finite. -/
noncomputable section
namespace LinearTest.Hon.FiniteImage
open Finset Filter
open scoped Classical Topology BigOperators

private theorem approx_minimum {X : Type} (ok : X → Prop) (d : X → ℝ)
    (hx : ∃ x, ok x) {ε : ℝ} (hε : 0 < ε) :
    ∃ x, ok x ∧ ∀ y, ok y → d x ^ 2 ≤ d y ^ 2 + ε := by
  let T : Set ℝ := {t | ∃ x, ok x ∧ d x ^ 2 = t}
  have hT : T.Nonempty := ⟨_,hx.choose,hx.choose_spec,rfl⟩
  have hb : BddBelow T := by
    refine ⟨0,?_⟩
    rintro _ ⟨y,_,rfl⟩
    exact sq_nonneg _
  obtain ⟨v,⟨x,ho,he⟩,hv⟩ := exists_lt_of_csInf_lt hT (lt_add_of_pos_right _ hε)
  rw [← he] at hv
  refine ⟨x,ho,fun y hy => hv.le.trans (add_le_add ?_ le_rfl)⟩
  exact csInf_le hb ⟨y,hy,rfl⟩

private theorem worst_slot {B Z I : Type} [Nonempty B] [Fintype Z] [Fintype I]
    (v : B → ℝ) (name : Z → I → B) : ∃ b, ∀ z i, v (name z i) ≤ v b := by
  by_cases h : (univ : Finset (Z × I)).Nonempty
  · obtain ⟨q,_,hq⟩ := exists_max_image univ (fun x : Z × I => v (name x.1 x.2)) h
    exact ⟨name q.1 q.2,fun z i => hq (z,i) (mem_univ _)⟩
  · exact ⟨Classical.arbitrary B,fun z i => (h ⟨(z,i),mem_univ _⟩).elim⟩

private theorem mean_bound {Z : Type} [Fintype Z] {v : Z → ℝ} {a : ℝ}
    (ha : 0 ≤ a) (hv : ∀ z, v z ≤ a) : (𝔼 z, v z) ≤ a := by
  by_cases h : (univ : Finset Z).Nonempty
  · exact expect_le h (fun z _ => hv z)
  · rw [not_nonempty_iff_eq_empty.mp h,expect_empty]
    exact ha

variable {B X Ω : ℕ → Type} [∀ n, Nonempty (B n)] [∀ n, Fintype (Ω n)] {k : ℕ}
    (ok : ∀ n, X n → Prop) (d : ∀ n, B n → X n → ℝ)
    (name : ∀ n, Ω n → Fin k → B n)
    (h : ∀ b : ∀ n, B n, ∃ M : ∀ n, X n, (∀ n, ok n (M n)) ∧
      Tendsto (fun n => d n (b n) (M n) ^ 2) atTop (𝓝 0))

include h in
theorem select_ports :
    ∃ (D : ∀ n, B n → X n) (e : ℕ → ℝ), (∀ n b, ok n (D n b)) ∧
      (∀ n, 0 ≤ e n) ∧ Tendsto e atTop (𝓝 0) ∧
      ∀ n z i, d n (name n z i) (D n (name n z i)) ^ 2 ≤ e n := by
  obtain ⟨Q,hQ,_⟩ := h (fun n => Classical.arbitrary (B n))
  choose D hv ha using fun n b =>
    approx_minimum (ok n) (d n b) ⟨Q n,hQ n⟩ (by positivity : (0:ℝ) < 1 / ((n:ℝ)+1))
  choose b hb using fun n => worst_slot (fun y => d n y (D n y) ^ 2) (name n)
  obtain ⟨M,hM,hl⟩ := h b
  refine ⟨D,fun n => d n (b n) (M n) ^ 2 + 1 / ((n:ℝ)+1),hv,fun n => by positivity,?_,?_⟩
  · simpa only [add_zero] using hl.add tendsto_one_div_add_atTop_nhds_zero_nat
  · exact fun n z i => (hb n z i).trans (ha n (b n) (M n) (hM n))

include h in
theorem select_slots :
    ∃ D : ∀ n, Ω n → Fin k → X n, (∀ n z i, ok n (D n z i)) ∧
      Tendsto (fun n => 𝔼 z, ∑ i, d n (name n z i) (D n z i) ^ 2) atTop (𝓝 0) := by
  obtain ⟨D,e,hD,he,hl,hb⟩ := select_ports ok d name h
  refine ⟨fun n z i => D n (name n z i),fun n z i => hD n _,?_⟩
  have hlim := hl.const_mul (k : ℝ)
  rw [mul_zero] at hlim
  refine squeeze_zero (fun n => expect_nonneg fun z _ => sum_nonneg fun i _ => sq_nonneg _)
    (fun n => ?_) hlim
  apply mean_bound (mul_nonneg (Nat.cast_nonneg _) (he n))
  intro z
  refine (sum_le_sum (s:=univ) fun i _ => hb n z i).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

end LinearTest.Hon.FiniteImage
