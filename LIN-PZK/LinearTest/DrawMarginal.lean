import LinearTest.DrawExact
import LinearTest.TestMarginal

/-! # Domination of actual occurrence counts by the tested marginals
This counts both signs and all repetitions, including occurrences
contributed by anchor tests. -/
noncomputable section
namespace LinearTest.Draw
open Finset Parity Test Correction
open scoped BigOperators Classical

variable {m : ℕ} {I : Type} (ext : GroupAt m → I)
  (name : Gamma → I) (s : Bits 4 → Gamma) (g : GroupAt m) (σ : I → Option (GroupAt m))
  (he : ∀ h, σ (ext h) = some h)
  (ha : ∀ a ∈ Set.range s, σ (name a) = none) (h : GroupAt m)

theorem block_occurrence (p : ℕ) [Fact p.Prime] (y : I) :
    Test.occurrence σ p y (block ext name s g) h =
      rawMean (block ext name s g) (fun w => tally σ w h) := by
  apply expect_congr rfl
  intro z _
  obtain ⟨w,hw⟩ := block_raw ext name s g z
  rw [hw]
  rfl

include he in
theorem tally_mul (a : GroupAt m) :
    (𝔼 b, tally σ (mulWord ext a b) h) =
      pointLaw a h + 2 * frequency (id : GroupAt m → GroupAt m) h := by
  have eq : (𝔼 b, pointLaw (a*b) h) = 𝔼 b, pointLaw b h :=
    Fintype.expect_equiv (Equiv.mulLeft a) _ _ (fun _ => rfl)
  have ht (b : GroupAt m) : tally σ (mulWord ext a b) h =
      pointLaw a h + (pointLaw b h + pointLaw (a*b) h) := by
    simp [tally,mulWord,he,pointLaw]
  simp only [ht,expect_add_distrib,Fintype.expect_const,eq]
  rw [two_mul]
  rfl

include he ha in
theorem occurrence_law (hm : 0 < m) (p : ℕ) [Fact p.Prime] (y : I) :
    let u := frequency (id : GroupAt m → GroupAt m) h
    let a := 𝔼 z, pointLaw (reduction m (s z)) h
    4 * Test.occurrence σ p y (block ext name s g) h =
      (21/64)^2 * (u + 2*u) +
        21/64 * (powerLaw m g h + 2*u) + 21/64 * (a + 2*u) + a := by
  rw [block_occurrence,block_law _ _ _ _ hm _ (by simp [tally])]
  have ht (z : Bits 4) :
      tally σ (anchorWord (name (s z)) (ext (reduction m (s z)))) h =
      pointLaw (reduction m (s z)) h := by
    simp [tally,anchorWord,he,ha _ (Set.mem_range_self z),pointLaw]
  simp only [ht,tally_mul ext σ he,expect_add_distrib,Fintype.expect_const]
  rfl

include he ha in
theorem occurrence_bound (hm : 0 < m) (p : ℕ) [Fact p.Prime] (y : I) :
    Test.occurrence σ p y (block ext name s g) h ≤
      3 * ∑ j, firstLaw (Set.range s) (reduction m) m g j h := by
  let law := firstLaw (Set.range s) (reduction m) m g
  let M := ∑ j, law j h
  have hl (j) : law j h ≤ M :=
    single_le_sum (f := fun i => law i h) (fun i _ => firstLaw_nn _ _ _ _ i h) (mem_univ j)
  have hu : frequency (id : GroupAt m → GroupAt m) h ≤ M := hl (.inl false)
  have hp : powerLaw m g h ≤ M := hl (.inl true)
  have hf : (𝔼 z, pointLaw (reduction m (s z)) h) ≤ M :=
    expect_le univ_nonempty (fun z _ => hl (.inr ⟨s z,Set.mem_range_self z⟩))
  have hn : 0 ≤ M := (frequency_nn _ _).trans hu
  have ho := occurrence_law ext name s g σ he ha h hm p y
  dsimp only at ho
  change _ ≤ 3 * M
  linarith only [ho,hu,hp,hf,hn]

end LinearTest.Draw
