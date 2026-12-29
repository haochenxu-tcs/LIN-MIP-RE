import TestResample
import TestCost
import IndexedHonest
import LinearTest.ReflectTable
import TapeOnly

/-!
## Compressing the distribution before the parity gadgets

A word with many descriptions needs only one slot identifier. Resampling
at this point, instead of after the parity compiler, lets the number of
distinct *tests* control the length of the final tape. The native
operators still have vanishing loss under the original distribution.
-/
noncomputable section
namespace PZK.TestResample
open LinearTest LinearTest.Parity Words Finset Filter
open scoped BigOperators Classical Topology
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 8192

variable {I : Type} {t : ℕ} (p : ℕ) [Fact p.Prime]
  (n L : ℕ) (w : Bits t → Test I) (y : I)

theorem m_pos : 0 < m w := card_pos.mpr (univ_nonempty.image w)

def game [Fintype I] := Test.game p n L (compact w) y

theorem four [Fintype I] : Game.ArityFour (game p n L w y) := Test.arity _ _ _ _ _

theorem tape [Fintype I] :
    (game p n L w y).tape = Nat.clog 2 (m w) + 1 + TestCost.extra p n L :=
  TestCost.tape_eq _ _ _ _ _

theorem sharp_tape [Fintype I] {K : ℝ} {a : ℕ} (ha : 2 ≤ a) (hk : 0 < K)
    (hm : (m w : ℝ) ≤ K * scale a) :
    ((game p n L w y).tape : ℝ) ≤ sharp a + (Real.logb 2 K + 2 + TestCost.extra p n L) := by
  rw [tape,Nat.cast_add,Nat.cast_add,Nat.cast_one]
  linarith only [clog_bound ha (m_pos w) hk hm]

def cost (A : ReflectSL.Native I p) (z : Test I) : ℝ :=
  letI := A.finite
  letI := A.decEq
  HS.dist₂ (word (ReflectSL.orient (ReflectSL.unitary A)) (Test.compile p y z)) 1 ^ 2

theorem nn (A : ReflectSL.Native I p) (z : Test I) : 0 ≤ cost p y A z := sq_nonneg _

theorem error_le (A : ReflectSL.Native I p) :
    ReflectSL.error A (fun z => Test.compile p y (w z)) ≤
    2 * ReflectSL.error A (fun z => Test.compile p y (compact w z)) :=
  (div_le_iff₀' (by norm_num : (0:ℝ) < 2)).mp (dominates w (cost p y A) (nn p y A))

/-- The native matrix sequence is for the *unresampled* words. All the
phase estimates from the reference game are retained. -/
theorem sequence {I : ℕ → Type} [∀ i, Fintype (I i)] {t : ℕ → ℕ}
    (v : ∀ i, Bits (t i) → Test (I i)) (z : ∀ i, I i)
    (hw : ∀ i b, Test.Bounded n L (v i b))
    (T : ∀ i, Game.Strategy (game p n L (v i) (z i)))
    (ht : Tendsto (fun i => 1 - Game.score (T i)) atTop (𝓝 0)) :
    ∃ A : ∀ i, ReflectSL.Native (I i) p,
      Tendsto (fun i => ReflectSL.error (A i) (fun b => Test.compile p (z i) (v i b))) atTop (𝓝 0) ∧
      Tendsto (fun i => ReflectSL.periodError (A i) (z i)) atTop (𝓝 0) ∧
      ∀ D : ∀ i, (A i).Mat,
        Tendsto (fun i => ReflectSL.phaseError (A i) (z i) (D i)) atTop (𝓝 0) →
        ∀ b : ℝ, b < 1 / 36 → ∀ᶠ i in atTop, b < (A i).mass (D i) := by
  obtain ⟨A,hA,hy,hD⟩ := Test.sequence p n L (fun i => compact (v i)) z
    (fun i => bounded _ (hw i)) T ht
  refine ⟨A,?_,hy,hD⟩
  have h := hA.const_mul (2:ℝ)
  rw [mul_zero] at h
  exact squeeze_zero (fun i => expect_nonneg (fun b _ => nn p (z i) (A i) (v i b)))
    (fun i => error_le p _ _ _) h

end PZK.TestResample

namespace PZK.IndexedTape.Plan
open LinearTest ChartsRecovery Table8 Parity
open scoped Classical
variable {K F H : Type} [Group F] [Fintype K] [DecidableEq K] [Fintype F]
  [Fintype H] {r : ℕ} (P : Plan K F r) (p : ℕ) [Fact p.Prime]

theorem compact_attained {M : ℕ} [NeZero M] (hp : (2 : ZMod p) ≠ 0)
    (f : Tape.Tables layout P.target M) (T : Entries F K H p M)
    {N L t : ℕ} (v : Bits t → Test (IndexedTape.Letter K F H))
    (hb : ∀ z, Test.Bounded N L (v z)) (hv : ∀ z, P.passes p f T (v z)) :
    Game.attained (TestResample.game p N L v none) := by
  apply P.attained p hp f T _ (TestResample.bounded _ hb)
  intro z
  obtain ⟨y,hy⟩ := TestResample.member v z
  rw [hy]
  exact hv y

end PZK.IndexedTape.Plan
