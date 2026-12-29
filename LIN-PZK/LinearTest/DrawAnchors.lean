import LinearTest.DrawTape

/-! # The actual tape covers every law required for G.1
Only the mass of successful draws is charged. Failed draws may
contribute additional copies of an empty word. -/
noncomputable section
namespace LinearTest.Draw
open Finset Parity Test Correction
open scoped BigOperators Classical

variable {m : ℕ} {I : Type} (ext : GroupAt m → I)
  (name : Gamma → I) (s : Bits 4 → Gamma) (g : GroupAt m)
  (hm : 0 < m) (f : W I → ℝ) (hn : ∀ w, 0 ≤ f w)

include hn in
theorem mean_nn {t : ℕ} (v : Bits t → Test I) : 0 ≤ rawMean v f := by
  apply expect_nonneg
  intro z _
  cases v z with
  | raw w => exact hn w
  | _ => exact le_rfl

include hm hn

theorem right_mean (h : GroupAt m) :
    21/64 * (𝔼 k, f (mulWord ext h k)) ≤ rawMean (right ext h) f := by
  rw [← draw_law hm (fun k => f (mulWord ext h k))]
  apply expect_le_expect
  intro z _
  unfold right
  cases draw z with
  | none => exact hn []
  | some => exact le_rfl

theorem both_mean :
    (21/64)^2 * (𝔼 h, 𝔼 k, f (mulWord ext h k)) ≤ rawMean (joinTests (both ext)) f := by
  rw [← pair_law hm (fun h k => f (mulWord ext h k)),join_mean]
  apply expect_le_expect
  intro x _
  apply expect_le_expect
  intro y _
  unfold both
  cases draw x with
  | none => exact hn []
  | some h =>
    change (draw y).elim 0 (fun k => f (mulWord ext h k)) ≤ rawValue f (right ext h y)
    unfold right
    cases draw y with
    | none => exact hn []
    | some => exact le_rfl

theorem powers_mean :
    21/64 * (𝔼 x : Bits m, 𝔼 k, f (mulWord ext (g ^ (slot m x).val) k)) ≤
      rawMean (joinTests (powers ext g)) f := by
  have he : (𝔼 x : Bits m, 𝔼 k, f (mulWord ext (g ^ (slot m x).val) k)) =
      𝔼 x : Bits m, 𝔼 k, f (mulWord ext (g ^ (Flat.bitsEquiv m x).val) k) := by
    apply Fintype.expect_equiv ((slot m).trans (Flat.bitsEquiv m).symm)
    intro x
    simp
  rw [he,mul_expect,join_mean]
  exact expect_le_expect fun x _ => right_mean ext hm f hn _

theorem fixed_mean (x : Bits 4) :
    21/64 * (𝔼 k, f (mulWord ext (reduction m (s x)) k)) ≤
      2^4 * rawMean (joinTests (fixedGen ext s)) f := by
  rw [join_mean]
  exact (right_mean ext hm f hn _).trans
    (tape_term (fun y => rawMean (fixedGen ext s y) f) (fun _ => mean_nn f hn _) x)

omit hm in
theorem anchor_mean (x : Bits 4) :
    f (anchorWord (name (s x)) (ext (reduction m (s x)))) ≤
      2^4 * rawMean (anchor ext name s) f :=
  tape_term (fun y => f (anchorWord (name (s y)) (ext (reduction m (s y)))))
    (fun _ => hn _) x

omit hm in
theorem block_bounds :
    let r := 4 * rawMean (block ext name s g) f
    rawMean (joinTests (both ext)) f ≤ r ∧
    rawMean (joinTests (powers ext g)) f ≤ r ∧
    rawMean (joinTests (fixedGen ext s)) f ≤ r ∧
    rawMean (anchor ext name s) f ≤ r := by
  dsimp only [block]
  rw [mix_mean,mix_mean,mix_mean]
  have h₁ := mean_nn f hn (joinTests (both ext))
  have h₂ := mean_nn f hn (joinTests (powers ext g))
  have h₃ := mean_nn f hn (joinTests (fixedGen ext s))
  have h₄ := mean_nn f hn (anchor ext name s)
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [h₁,h₂,h₃,h₄]

omit hn in
theorem block_coverage :
    AnchorCoverage (Set.range s) (reduction m) ext name (block ext name s g) 256
      (firstLaw (Set.range s) (reduction m) m g) := by
  have hu (f : W I → ℝ) (hn : ∀ w, 0 ≤ f w) :
      (𝔼 h, 𝔼 k, f (mulWord ext h k)) ≤ 256 * rawMean (block ext name s g) f := by
    linarith only [both_mean ext hm f hn,(block_bounds ext name s g f hn).1,
      mean_nn f hn (block ext name s g)]
  have hf (u : Gamma) (hs : u ∈ Set.range s) (f : W I → ℝ) (hn : ∀ w, 0 ≤ f w) :
      (𝔼 k, f (mulWord ext (reduction m u) k)) ≤ 256 * rawMean (block ext name s g) f := by
    obtain ⟨x,rfl⟩ := hs
    linarith only [fixed_mean ext s hm f hn x,(block_bounds ext name s g f hn).2.2.1,
      mean_nn f hn (block ext name s g)]
  refine ⟨hu,hf,?_,?_⟩
  · rintro _ ⟨x,rfl⟩ f hn
    linarith only [anchor_mean ext name s f hn x,(block_bounds ext name s g f hn).2.2.2,
      mean_nn f hn (block ext name s g)]
  · intro j f hn
    rcases j with (_|_)|u
    · rw [firstLaw,frequency_apply]
      exact hu f hn
    · rw [firstLaw]
      unfold powerLaw
      rw [frequency_apply]
      linarith only [powers_mean ext g hm f hn,(block_bounds ext name s g f hn).2.1,
        mean_nn f hn (block ext name s g)]
    · simp only [firstLaw,pointLaw,ite_mul,zero_mul,one_mul,sum_ite_eq,mem_univ,if_true]
      exact hf _ u.property f hn

end LinearTest.Draw
