import Recovery.MassCut
import Recovery.MassOptimal

/-!
# Detecting a forbidden cut from a violation of H1

On a level set of h = Mf - λf above the threshold qμ+a (μ = mean f),
the average bound Mf ≥ h forces a deficit below the mass floor.
The violation of H1 ensures that this level set also has substantial
mass. Crossing counts then force substantial energy of h.
-/
noncomputable section
namespace LinearTest.Pruning.Corners
open Finset Repair
open scoped BigOperators Classical

variable {F V E : Type} [Fintype F] [Fintype V] (G : Corners F V E)

theorem defect_shift (q l : ℝ) (f : V → ℝ) :
    G.defect q l f = G.dot f (G.shift l f) - q * (G.mean f)^2 := by
  rw [defect,shift,G.dot_minus_r,G.dot_scale_r,G.dot_self,G.dot_walk]
  ring

omit [Fintype F] [Fintype V] in
private theorem floor_bound {a b q μ : ℝ} (ha : 0 < a) (hμ : μ ∈ Set.Icc (0:ℝ) 2)
    (hb : a < b) (h : (q*μ+a)*b ≤ μ) : a^3/2 < b*(1-q*b) := by
  have h₁ : a*b ≤ μ*(1-q*b) := by linarith only [h]
  have h₂ := mul_pos ha (ha.trans hb)
  have h₃ : 0 < 1-q*b := pos_of_mul_pos_right (h₂.trans_le h₁) hμ.1
  have h₄ : a*a < 2*(1-q*b) := (mul_lt_mul_of_pos_left hb ha).trans_le
    (h₁.trans (mul_le_mul_of_nonneg_right hμ.2 h₃.le))
  linarith only [mul_lt_mul_of_pos_left h₄ ha,mul_lt_mul_of_pos_right hb h₃]

theorem forbidden_cut {q l a θ : ℝ} {f : V → ℝ}
    (ha : 0 < a) (hq : 0 ≤ q) (hl : 0 ≤ l) (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 2)
    (hd : 8*a < G.defect q l f) (ht : θ ∈ Set.Icc (q*G.mean f+a) (q*G.mean f+2*a)) :
    let B := {x | θ < G.shift l f x}
    a^3/2 < G.Bmass B*(1-q*G.Bmass B) := by
  intro B
  have hm : G.mean f ∈ Set.Icc (0:ℝ) 2 := by
    constructor
    · exact expect_nonneg fun i _ => (hf _).1
    · exact (expect_le_expect (s := univ) (fun i _ => (hf (G.base i)).2)).trans
        (flag_const_le (F:=F) (by norm_num))
  have ht' : 0 ≤ q*G.mean f+2*a :=
    add_nonneg (mul_nonneg hq hm.1) (by positivity)
  have hu (x : V) : G.shift l f x ≤ G.walk f x :=
    sub_le_self _ (mul_nonneg hl (hf x).1)
  have h₁ (x : V) : f x * G.shift l f x ≤
      (q * G.mean f + 2*a) * f x + 4 * ind (x ∈ B) := by
    by_cases h : θ < G.shift l f x
    · have hb : x ∈ B := h
      simp only [ind,if_pos hb,mul_one]
      have hh := mul_le_mul_of_nonneg_left ((hu x).trans (G.walk_box hf x).2) (hf x).1
      linarith only [hh,(hf x).2,mul_nonneg ht' (hf x).1]
    · have hb : x ∉ B := h
      simp only [ind,if_neg hb,mul_zero,add_zero]
      rw [mul_comm (f x)]
      exact mul_le_mul_of_nonneg_right ((not_lt.mp h).trans ht.2) (hf x).1
  have h₂ : G.dot f (G.shift l f) ≤ (q * G.mean f + 2*a) * G.mean f + 4 * G.Bmass B := by
    simpa only [dot,mean,Bmass,expect_add_distrib,← mul_expect] using
      (expect_le_expect (s := (univ : Finset F)) fun i _ => h₁ (G.base i))
  rw [G.defect_shift] at hd
  refine floor_bound ha hm ?_ ?_
  · linarith only [h₂,hd,mul_le_mul_of_nonneg_left hm.2 ha.le]
  · have hh (x : V) : (q*G.mean f+a) * ind (x ∈ B) ≤ G.walk f x := by
      by_cases hb : x ∈ B
      · simp only [ind,if_pos hb,mul_one]
        exact ht.1.trans ((show θ ≤ G.shift l f x from le_of_lt hb).trans (hu x))
      · simpa only [ind,if_neg hb,mul_zero] using (G.walk_box hf x).1
    have hw := (expect_le_expect (s := (univ : Finset F)) fun i _ => hh (G.base i))
    rw [← mul_expect] at hw
    exact hw.trans_eq (G.walk_mean f)

theorem violation_energy {p : ℕ} [Fact p.Prime] {γ : ℝ}
    (hg : 0 < γ) (hg' : γ < 1/2) (hp : 1/(p:ℝ) ≤ γ^2)
    (hc : ∀ x, ∃ (U : Type) (_ : AddCommGroup U) (_ : Module (ZMod p) U) (_ : Fintype U),
      Nonempty (G.Original x p U))
    {q : ℕ} {f : V → ℝ} (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 2)
    (ho : G.ApproxH1 q (γ/(1-γ)) (G.defect q (γ/(1-γ)) f))
    {a η : ℝ} (ha : 0 < a) (hcut : ∀ B, G.edgeGap B ≤ η →
      G.Bmass B * (1 - q*G.Bmass B) ≤ a^3/2)
    (hd : 8*a < G.defect q (γ/(1-γ)) f) {N : ℕ} (hN : 0 < N) :
    (N:ℝ)*η < 1 + (N:ℝ)/(a/N)^2 * (72 * G.error) := by
  let T := q * G.mean f + a
  let h := G.shift (γ/(1-γ)) f
  have hδ : 0 < a/N := by positivity
  have hσ := G.sum_crossings (N:=N) h T hδ
  have hl : 0 ≤ γ/(1-γ) := div_nonneg hg.le (by linarith)
  have hb (j : Fin N) : η < G.edgeGap (high h T (a/N) j) := by
    have h₁ : 0 ≤ a/N*j.val := by positivity
    have h₂ : a/N*j.val ≤ a :=
      (mul_le_mul_of_nonneg_left (show (j.val:ℝ) ≤ N by exact_mod_cast j.isLt.le) hδ.le).trans_eq
        (div_mul_cancel₀ _ (by positivity))
    have hw := G.forbidden_cut ha (Nat.cast_nonneg q) hl hf hd
      (θ:=T+a/N*j.val) (by unfold T; constructor <;> linarith only [h₁,h₂])
    exact lt_of_not_ge fun he => (not_le.mpr hw) (hcut _ he)
  have hτ : (N:ℝ)*η < ∑ j : Fin N, G.edgeGap (high h T (a/N) j) := by
    have he : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0,hN⟩,mem_univ _⟩
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
      (sum_lt_sum_of_nonempty he fun j _ => hb j)
  refine (hτ.trans_le hσ).trans_le (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  have hw := G.shifted_dissipation hg hg' hp hc hf ho
  unfold h
  linarith only [hw]

end LinearTest.Pruning.Corners
