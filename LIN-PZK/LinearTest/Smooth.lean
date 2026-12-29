import LinearTest.SmoothLocal
import LinearTest.SmoothRound

/-! # Local smoothing for property (T) groups (P Lemma J.1)

Finite multiplication tests on a set imply smoothing. The cut counts
directed edges and includes repeated labels. The proof uses no freeness
hypothesis, inverse-pair condition, or identity label.
-/
noncomputable section
namespace LinearTest.Smooth
open ExpanderMass Decomp Equiv Finset
open scoped Classical symmDiff

variable {Γ I X : Type} [Group Γ] [Fintype I] [Fintype X]

theorem scaled_energy {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (V : I → F ≃ₗᵢ[ℂ] F) (f y : F) {ε : ℝ} (he : 0 < ε)
    (hf : ‖f‖ ≤ 2 * ‖y‖) (hl : ‖lap V f‖ ≤ ‖y‖ * ε) :
    ∑ i, ‖V i f - f‖^2 ≤ 2 * ε * ‖y‖^2 := by
  refine (energy V f).trans ?_
  calc
    _ ≤ (‖y‖ * ε) * (2 * ‖y‖) :=
      mul_le_mul hl hf (norm_nonneg f) (mul_nonneg (norm_nonneg y) he.le)
    _ = _ := by ring

set_option maxHeartbeats 300000 in
theorem rescale (σ : I → Perm X) (s : Set X) (x : Vec X) {C ε : ℝ}
    (he : 0 < ε) (d : ℝ) (hd : 0 < d) (hd' : d^2 = 2 * cost σ s)
    (hx : ‖x‖ < C)
    (hb : (32 * C^2 + 2) * cost σ s < mass s / 2)
    (hx' : ‖lap (move ∘ σ) (((d:ℂ)⁻¹ • mark s) - x)‖ < ε) :
    ∃ f : Vec X,
      16 * ‖f - mark s‖^2 ≤ (32 * C^2 + 2) * cost σ s ∧ ‖f‖^2 ≤ 4 * mass s ∧
      (∑ i, ‖move (σ i) f - f‖^2) ≤ 2 * ε * mass s := by
  have hn : ‖(d:ℂ)‖ = d := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd]
  have hd0 : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  let z := (d:ℂ) • x
  have hz : ‖z‖^2 ≤ 2 * cost σ s * C^2 := by
    unfold z
    rw [norm_smul,hn,mul_pow,hd']
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx.le 2)
      (by rw [← hd']; positivity)
  have hc : 0 ≤ cost σ s := by nlinarith only [hd']
  have hc' : 0 ≤ C^2 * cost σ s := by positivity
  have hz' : ‖z‖ ≤ ‖mark s‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [mark_sq]
    linarith only [hb,hz,hc,hc']
  have hd'' : d ≤ ‖mark s‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [hd',mark_sq]
    linarith only [hb,hc,hc']
  let f := mark s - z
  have hf : ‖f‖ ≤ 2 * ‖mark s‖ := by
    unfold f
    linarith only [norm_sub_le (mark s) z,hz']
  refine ⟨f,?_,?_,?_⟩
  · unfold f
    rw [sub_right_comm,sub_self,zero_sub,norm_neg]
    linarith only [hz,hc]
  · have h := pow_le_pow_left₀ (norm_nonneg _) hf 2
    rwa [mul_pow,mark_sq,show (2:ℝ)^2 = 4 by norm_num] at h
  · have hl : ‖lap (move ∘ σ) f‖ ≤ ‖mark s‖ * ε := by
      have ef : f = (d:ℂ) • ((d:ℂ)⁻¹ • mark s - x) := by
        rw [smul_sub,smul_inv_smul₀ hd0]
      change ‖operator (move ∘ σ) f‖ ≤ _
      rw [ef,map_smul,norm_smul,hn]
      exact mul_le_mul hd'' hx'.le (norm_nonneg _) (norm_nonneg _)
    rw [← mark_sq]
    exact scaled_energy (F := Vec X) (move ∘ σ) f (mark s) he hf hl

theorem smoothing_raw [Countable Γ] (a : I → Γ) (h : RelativeT.Property Γ ⊤)
    (ha : Subgroup.closure (Set.range a) = ⊤) :
    ∃ c h : ℝ, 0 < c ∧ 0 < h ∧ ∀ α : ℝ, 0 < α →
      ∃ R : Finset (Γ × Γ), ∀ (X : Type) [Fintype X] (σ : Γ → Perm X) (s : Set X),
        (∀ t ∈ R, ∀ x ∈ s, σ t.1 (σ t.2 x) = σ (t.1*t.2) x) →
        cost (σ ∘ a) s < h * mass s →
        ∃ U : Set X, mass (U ∆ s) ≤ c * cost (σ ∘ a) s ∧
          c * cost (σ ∘ a) s < mass s / 2 ∧ cost (σ ∘ a) U ≤ α * mass U := by
  obtain ⟨C,hC,hsol⟩ := local_solution a h ha
  let c := 32 * C^2 + 2
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c,1 / (2*c),hc,by positivity,fun α hα => ?_⟩
  obtain ⟨ε,he,hr⟩ := rounded I α hα
  obtain ⟨R,hR⟩ := hsol ε he
  refine ⟨R,?_⟩
  intro X _ σ s hgood hb
  have hb' : c * cost (σ ∘ a) s < mass s / 2 := by
    have h' := mul_lt_mul_of_pos_left hb hc
    convert h' using 1
    field_simp
    ring
  have hn : 0 ≤ cost (σ ∘ a) s := sum_nonneg fun _ _ => mass_nonneg _
  rcases hn.eq_or_lt with hz | hp
  · refine ⟨s,?_,hb',?_⟩
    · simp [←hz,mass,points]
    · rw [←hz]
      exact mul_nonneg hα.le (mass_nonneg _)
  have hs : 0 < mass s := by linarith only [(mul_pos hc hp).trans hb']
  have hsn : 0 < (points s).card := by exact_mod_cast (show 0 < ((points s).card : ℝ) from hs)
  letI : Nonempty X := ⟨(card_pos.mp hsn).choose⟩
  let d := Real.sqrt (2 * cost (σ ∘ a) s)
  have hd : 0 < d := by unfold d; positivity
  have hd' : d^2 = 2 * cost (σ ∘ a) s := Real.sq_sqrt (by positivity)
  let u := (d:ℂ)⁻¹ • mark s
  have hl (t : Γ × Γ) (ht : t ∈ R) :
      move (σ t.1) (move (σ t.2) u) = move (σ (t.1*t.2)) u := by
    simp only [u,map_smul,mark_law _ _ _ _ (hgood t ht)]
  have hg (i : I) : ‖move (σ (a i)) u - u‖ ≤ 1 := by
    unfold u
    rw [map_smul,← smul_sub,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd,
      inv_mul_le_iff₀ hd,mul_one]
    apply le_of_sq_le_sq _ hd.le
    rw [grad_mark,hd']
    exact mul_le_mul_of_nonneg_left (single_le_sum (f := fun j => mass (boundary (σ (a j)) s))
      (fun _ _ => mass_nonneg _) (mem_univ i)) (by norm_num)
  obtain ⟨x,hx,hx'⟩ := hR (Vec X) (move ∘ σ) u hl hg
  obtain ⟨f,hf,hf',hf''⟩ := rescale (σ ∘ a) s x he d hd hd' hx hb' hx'
  obtain ⟨U,hU,hU'⟩ := hr X (σ ∘ a) s f hf' hf''
  have hdist : mass (U ∆ s) ≤ c * cost (σ ∘ a) s := hU.trans hf
  exact ⟨U,hdist,hb',hU'.trans (mul_le_mul_of_nonneg_left
    (by linarith only [mass_diff s U,hdist.trans_lt hb']) hα.le)⟩

theorem smoothing [Countable Γ] (a : I → Γ) (h : RelativeT.Property Γ ⊤)
    (ha : Subgroup.closure (Set.range a) = ⊤) :
    ∃ c h : ℝ, 0 < c ∧ 0 < h ∧ ∀ α : ℝ, 0 < α →
      ∃ R : Finset (Γ × Γ), ∀ (X : Type) [Fintype X] (σ : Γ → Perm X) (s : Set X),
        (∀ t ∈ R, ∀ x ∈ s, σ t.1 (σ t.2 x) = σ (t.1*t.2) x) →
        cut (σ ∘ a) s < h * density s →
        ∃ U : Set X, density (U ∆ s) ≤ c * cut (σ ∘ a) s ∧
          c * cut (σ ∘ a) s < density s / 2 ∧ cut (σ ∘ a) U ≤ α * density U := by
  obtain ⟨c,b,hc,hb,ht⟩ := smoothing_raw a h ha
  refine ⟨c,b,hc,hb,fun α hα => ?_⟩
  obtain ⟨R,hR⟩ := ht α hα
  refine ⟨R,?_⟩
  intro X _ σ s hgood hcut
  have hd : 0 < density s := pos_of_mul_pos_right ((cut_nn _ _).trans_lt hcut) hb.le
  letI : Nonempty X := ⟨(Decomp.nonempty hd).choose⟩
  have hn : 0 < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hd' (A : Set X) : density A = mass A / Fintype.card X := rfl
  rw [cost_eq,hd',← mul_div_assoc,div_lt_div_iff_of_pos_right hn] at hcut
  obtain ⟨U,hU,hU',hU''⟩ := hR X σ s hgood hcut
  refine ⟨U,?_,?_,?_⟩
  · rwa [hd',cost_eq,← mul_div_assoc,div_le_div_iff_of_pos_right hn]
  · rwa [cost_eq,hd',← mul_div_assoc,div_right_comm (mass s),div_lt_div_iff_of_pos_right hn]
  · rwa [cost_eq,hd',← mul_div_assoc,div_le_div_iff_of_pos_right hn]

end LinearTest.Smooth
