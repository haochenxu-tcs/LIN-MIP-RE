import LinearTest.TestAnchors

/-!
# Fair tape probabilities for the three multiplication laws (P §2.1)

All counts refer to the sampler with its actual tape length. Distinct
exponents and distinct pairs of group elements producing the same word
are counted with multiplicity. No uniformity of the powers on the full
group and no injectivity of the external labels is required.
-/

noncomputable section
namespace LinearTest.Test
open Finset Parity Correction
open scoped BigOperators Classical

section Tapes
variable {I Ω F : Type} {t : ℕ}

def tapeProb (v : Bits t → Test I) (w : W I) : ℝ :=
  ((univ.filter fun z => v z = .raw w).card : ℝ) / (2:ℝ)^t

def frequency [Fintype Ω] (q : Ω → F) (h : F) : ℝ :=
  𝔼 z, if q z = h then (1:ℝ) else 0

theorem frequency_nn [Fintype Ω] (q : Ω → F) (h : F) : 0 ≤ frequency q h := by
  apply expect_nonneg
  intro i _
  split <;> norm_num

theorem frequency_apply [Fintype Ω] [Fintype F] (q : Ω → F) (f : F → ℝ) :
    ∑ h, frequency q h * f h = 𝔼 z, f (q z) := by
  unfold frequency
  simp only [expect_mul, ← expect_sum_comm]
  simp [ite_mul]

theorem frequency_total [Fintype Ω] [Nonempty Ω] [Fintype F] (q : Ω → F) :
    ∑ h, frequency q h = 1 := by
  simpa only [mul_one, Fintype.expect_const] using frequency_apply q (fun _ => 1)

theorem tapeProb_eq (v : Bits t → Test I) (w : W I) :
    tapeProb v w = frequency v (.raw w) := by
  simp [tapeProb, frequency, Fintype.expect_eq_sum_div_card, bit_card, ← sum_filter]

private theorem apply_le (v : Bits t → Test I) (s : Finset (W I)) (f : W I → ℝ)
    (hf : ∀ w, 0 ≤ f w) : (∑ w ∈ s, tapeProb v w * f w) ≤ rawMean v f := by
  simp only [tapeProb_eq, frequency, expect_mul, ← expect_sum_comm]
  apply expect_le_expect
  intro z _
  cases v z with
  | raw w =>
    by_cases h : w ∈ s
    · simp [ite_mul, h, rawValue]
    · simp [ite_mul, h, rawValue, hf]
  | mask _ | second _ _ => simp [rawValue]

/-- Convert pointwise probability domination into expectation domination.
Only words in the finite support of the intended branch are summed. -/
theorem covered [Fintype Ω] (v : Bits t → Test I) {C : ℝ} (hC : 0 ≤ C)
    (q : Ω → W I) (h : ∀ w, frequency q w ≤ C * tapeProb v w)
    (f : W I → ℝ) (hf : ∀ w, 0 ≤ f w) :
    (𝔼 z, f (q z)) ≤ C * rawMean v f := by
  let s := univ.image q
  have he : (∑ w ∈ s, frequency q w * f w) = 𝔼 z, f (q z) := by
    simp only [frequency, expect_mul, ← expect_sum_comm]
    apply expect_congr rfl
    intro z _
    have hm : q z ∈ s := mem_image_of_mem q (mem_univ z)
    simp [ite_mul, hm]
  rw [← he]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (apply_le v s f hf) hC)
  rw [mul_sum]
  refine sum_le_sum fun w _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h w) (hf w)

/-- The exponent has exactly m fair bits. -/
def powerLaw [Group F] (m : ℕ) (g h : F) : ℝ :=
  frequency (fun z : Bits m => g ^ (slot m z).val) h

theorem powerLaw_count [Group F] (m : ℕ) (g h : F) :
    powerLaw m g h =
      ((univ.filter fun i : Fin (2^m) => g ^ i.val = h).card : ℝ) / (2:ℝ)^m := by
  have he : powerLaw m g h = 𝔼 i : Fin (2^m), if g ^ i.val = h then (1:ℝ) else 0 :=
    Fintype.expect_equiv (slot m) _ _ (fun _ => rfl)
  rw [he]
  simp [Fintype.expect_eq_sum_div_card, ← sum_filter]

end Tapes

section Coverage
variable {Γ F I : Type} [Group Γ] [Group F] [Fintype F] {t : ℕ}
    (S : Set Γ) (q : Γ →* F) (m : ℕ) (g : F)

/-- The left factor is uniform on F, a uniform power, or a fixed
generator image. The common right factor is independent and uniform. -/
def firstLaw : (Bool ⊕ ↥S) → F → ℝ
  | .inl false => frequency (id : F → F)
  | .inl true => powerLaw m g
  | .inr a => pointLaw (q a.val)

theorem firstLaw_nn (j : Bool ⊕ ↥S) (h : F) : 0 ≤ firstLaw S q m g j h := by
  rcases j with (_|_)|a
  · exact frequency_nn _ _
  · exact frequency_nn _ _
  · exact pointLaw_nonneg _ _

theorem firstLaw_total (j : Bool ⊕ ↥S) : ∑ h, firstLaw S q m g j h = 1 := by
  rcases j with (_|_)|a
  · exact frequency_total _
  · exact frequency_total _
  · exact pointLaw_sum _

/-- Actual lower bounds on the tape mass of each raw word suffice.
The separate power branch is required even when the uniform branch
is present. A failed draw may use any other test. -/
theorem coverage_of_tape (ext : F → I) (a : Γ → I) (v : Bits t → Test I)
    {C : ℝ} (hC : 0 ≤ C)
    (hu : ∀ w, frequency (fun x : F × F => mulWord ext x.1 x.2) w ≤ C * tapeProb v w)
    (hp : ∀ w, frequency (fun x : Bits m × F =>
      mulWord ext (g ^ (slot m x.1).val) x.2) w ≤ C * tapeProb v w)
    (hf : ∀ u ∈ S, ∀ w, frequency (mulWord ext (q u)) w ≤ C * tapeProb v w)
    (ha : ∀ u ∈ S, 1 ≤ C * tapeProb v (anchorWord (a u) (ext (q u)))) :
    AnchorCoverage S q ext a v C (firstLaw S q m g) := by
  have unif (f : W I → ℝ) (hn : ∀ w, 0 ≤ f w) :
      (𝔼 h, 𝔼 k, f (mulWord ext h k)) ≤ C * rawMean v f := by
    have ht := covered v hC _ hu f hn
    rwa [← univ_product_univ, expect_product] at ht
  refine ⟨unif, fun u hs => covered v hC _ (hf u hs), ?_, ?_⟩
  · intro u hs f hn
    have ht := mul_le_mul_of_nonneg_right (ha u hs) (hn (anchorWord (a u) (ext (q u))))
    rw [one_mul, mul_assoc] at ht
    refine ht.trans (mul_le_mul_of_nonneg_left ?_ hC)
    simpa only [sum_singleton] using apply_le v {anchorWord (a u) (ext (q u))} f hn
  · intro j f hn
    rcases j with (_|_)|u
    · rw [firstLaw, frequency_apply]
      exact unif f hn
    · rw [firstLaw]
      unfold powerLaw
      rw [frequency_apply]
      have ht := covered v hC _ hp f hn
      rwa [← univ_product_univ, expect_product] at ht
    · simp only [firstLaw, pointLaw, ite_mul, zero_mul, one_mul, sum_ite_eq, mem_univ, if_true]
      exact covered v hC _ (hf u.val u.property) f hn

end Coverage
end LinearTest.Test
