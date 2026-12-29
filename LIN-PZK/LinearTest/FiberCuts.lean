import LinearTest.ComponentMatch
import LinearTest.ChartsRecovery

/-! # From expansion on the edited subgroup components to majority colors (D.2) -/
noncomputable section
namespace LinearTest.ChartsRecovery
open Finset Equiv ExpanderMass
open scoped BigOperators Classical

variable {X L S : Type} [Fintype X] [Fintype S]

def rate (P : X → Prop) : ℝ := (failures P : ℝ) / Fintype.card X

theorem rate_expect (P : X → Prop) :
    rate P = 𝔼 x, if P x then (0:ℝ) else 1 := by
  simp [rate,failures,card_filter,Fintype.expect_eq_sum_div_card,ite_not]

theorem rate_nonneg (P : X → Prop) : 0 ≤ rate P := by unfold rate; positivity

theorem rate_mono {P Q : X → Prop} (h : ∀ x, P x → Q x) :
    rate Q ≤ rate P :=
  div_le_div_of_nonneg_right (by exact_mod_cast failures_mono h) (by positivity)

theorem rate_both (P Q : X → Prop) : rate (fun x => P x ∧ Q x) ≤ rate P + rate Q := by
  unfold rate
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast failures_and P Q) (by positivity)

theorem rate_eq (f g : X → L) :
    rate (fun x => f x = g x) = density {x | f x ≠ g x} := by
  unfold rate density points failures
  congr 3
  ext x
  simp

theorem rate_d (f g : Perm X) :
    rate (fun x => f x = g x) = Hamming.d f g := rate_eq _ _

theorem count_le [Nonempty X] {P : X → Prop} {e : ℝ} (h : rate P ≤ e) :
    failures P ≤ ⌊e * Fintype.card X⌋₊ :=
  Nat.le_floor ((div_le_iff₀ (by positivity : (0:ℝ) < Fintype.card X)).mp h)

theorem rate_card [Nonempty X] (P : X → Prop) :
    rate P * Fintype.card X = (failures P : ℝ) :=
  div_mul_cancel₀ _ (by positivity)

theorem majority [Nonempty X] [Fintype L] (f : X → L) {σ : S → Perm X}
    {h : ℝ} (hh : 0 < h) (he : Expands σ h) :
    ∃ a, h * failures (fun x => f x = a) ≤ ∑ j, (failures (fun x => f (σ j x) = f x) : ℝ) := by
  obtain ⟨a,ha⟩ := Component.large_fiber hh he f
  refine ⟨a,?_⟩
  have hmass : 1 - Component.mass f a = rate (fun x => f x = a) := by
    rw [Component.mass, ← density_compl, rate_eq f (fun _ => a)]
    rfl
  rw [hmass,le_div_iff₀ hh,mul_comm] at ha
  have hb := mul_le_mul_of_nonneg_right ha (by positivity : (0:ℝ) ≤ Fintype.card X)
  rw [mul_assoc,rate_card,Component.cuts,sum_mul] at hb
  simp_rw [← rate_eq,rate_card] at hb
  exact hb

def onPart {D : Type} {P : X → D} {σ : S → Perm X}
    (hs : ∀ j x, P (σ j x) = P x) (a : D) (j : S) : Perm {x // P x = a} :=
  (σ j).subtypePerm fun x => by rw [hs]

theorem split_count {D : Type} [Fintype D] (P : X → D) (Q : X → Prop) :
    (∑ a, (failures fun x : {x // P x = a} => Q x : ℝ)) = (failures Q : ℝ) := by
  simp only [failures, card_filter, Nat.cast_sum]
  exact Fintype.sum_fiberwise P (fun x => ((if ¬ Q x then 1 else 0 : ℕ) : ℝ))

theorem partition_round {D : Type} [Fintype D] [Nonempty X] [Fintype L] [Nonempty L]
    (P : X → D) (σ : S → Perm X) (hs : ∀ j x, P (σ j x) = P x)
    {h : ℝ} (hh : 0 < h) (he : ∀ a, Expands (onPart hs a) h) (f : X → L) :
    ∃ q : D → L, rate (fun x => f x = q (P x)) ≤
      (∑ j, rate (fun x => f (σ j x) = f x)) / h := by
  have step (a : D) : ∃ b, h * failures (fun x : {x // P x = a} => f x = b) ≤
      ∑ j, (failures (fun x : {x // P x = a} => f (σ j x) = f x) : ℝ) := by
    cases isEmpty_or_nonempty {x // P x = a} with
    | inl => exact ⟨Classical.arbitrary L,by simp [failures]⟩
    | inr hn =>
      have t := majority (fun x : {x // P x = a} => f x) hh (he a)
      exact t
  choose q hq using step
  refine ⟨q,?_⟩
  have hc (a : D) : h * failures (fun x : {x // P x = a} => f x = q (P x)) ≤
      ∑ j, (failures (fun x : {x // P x = a} => f (σ j x) = f x) : ℝ) := by
    have hx (x : {x // P x = a}) : P x = a := x.property
    simpa only [hx] using hq a
  have hu := sum_le_sum (s := univ) (fun a _ => hc a)
  rw [← mul_sum,split_count P (fun x => f x = q (P x)),sum_comm] at hu
  have hx (j : S) := split_count P (fun x => f (σ j x) = f x)
  simp_rw [hx] at hu
  rw [le_div_iff₀ hh,mul_comm,rate,← mul_div_assoc]
  simp only [rate,← sum_div]
  exact div_le_div_of_nonneg_right hu (by positivity)

end LinearTest.ChartsRecovery
