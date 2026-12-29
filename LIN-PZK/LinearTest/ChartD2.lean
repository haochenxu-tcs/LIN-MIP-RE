import LinearTest.ChartWords
import LinearTest.SmoothChart

/-! # P D.2(ii) for the integral block group, conditional on (T) of SL

Group words are multiplied in the order written. Permutations are applied
in reverse product order. Right action of a positive translation corresponds
to reading at the inverse permutation, exactly as in BitGame.target. -/
noncomputable section
namespace LinearTest.ChartsRecovery
open Filter Equiv Hamming Finset ExpanderMass Decomp
open scoped Topology Classical BigOperators Matrix
open Words Chart

variable {I S R L : Type} [Fintype I] [Fintype S] [Fintype R]
    {r : ℕ} {l : Filter ℕ} {X : ℕ → Type} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    (Y : ∀ i, R → Perm (X i)) (D : I → Shape r)
    (w : I → S → Test.W R) (off : (Fin r → ℤ) → Test.W R)
    {d : ℕ} (a : R → Block d r) (b : ∀ j, S → stabilizer d (D j).v)

theorem block_translation (d : ℕ) (x y : Fin r → ℤ) :
    translation d (x+y) = translation d x * translation d y := by
  change _ = blockMul _ _
  apply Block.ext <;> simp [blockMul,translation]

/-- Both group-property inputs for the sampling group and all its
stabilizers are derived from just the middle special linear factor. -/
theorem block_recovery [Fintype L] [Nonempty L] (hd : 2 ≤ d) (ht : RelativeT.Property (Levi.SL d) ⊤)
    (ha : Subgroup.closure (Set.range a) = ⊤)
    (hb : ∀ j, Subgroup.closure (Set.range (b j)) = ⊤)
    (hw : ∀ j s, (word (Atom.orient a) (w j s))⁻¹ = (b j s).val)
    (hoff : ∀ z, word (Atom.orient a) (off z) = translation d z)
    (hrel : Laws a Y l) (hl : l ≤ atTop)
    {q : ℕ} {F : Finset (Fin r → ℤ)} (Q : ℕ → Tape r I L)
    (hq : ∀ i, Limited (Q i) q F) (π : ∀ i, (Q i).J → X i → L)
    (hloss : Tendsto (fun i => nativeLoss (Q i) w off (read (Y i)) (π i)) l (𝓝 0)) :
    ∃ (M : ℕ → ℕ) (_ : ∀ i, NeZero (M i)) (f : ∀ i, Tape.Tables D (Q i) (M i)),
      Tendsto (fun i => joint D (Q i) (M i) (f i)) l (𝓝 0) := by
  have hpB (j : I) := Levi.chart_stabilizer hd ht _ _ (D j).split
  refine word_sequence Y D w off a (fun j => stabilizer d (D j).v) b
    (fun z => (translation d z)⁻¹) (Levi.chart hd ht r) hpB ha hb ?_ ?_ ?_ hw ?_
    hrel hl Q hq π hloss
  · intro x y
    dsimp only
    rw [add_comm,block_translation,mul_inv_rev]
  · intro x g
    exact (Commute.inv_left (show Commute (translation d x) g from (central g x).symm)).eq
  · intro j z h
    apply Subgroup.inv_mem
    rw [mem_stabilizer]
    exact ⟨h,fun _ => Matrix.zero_vecMul _⟩
  · intro z
    rw [hoff]

end LinearTest.ChartsRecovery
