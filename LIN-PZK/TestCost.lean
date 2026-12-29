import LinearTest.Test

/-!
# Exact fair tape length of the parity compiler

The input tape is used once. The remaining coins sample a marker pair, select
the marker branch, sample a row slot, and choose the two singleton branches.
Their number depends only on the fixed prime and test width bounds.
-/

noncomputable section
namespace PZK.TestCost
open LinearTest

def extra (p : ℕ) [Fact p.Prime] (n L : ℕ) : ℕ :=
  ReflectWord.slots (ZMod p) + 1 + WordGame.bits (2 * max (Test.bound p n L) 3) + 2

theorem tape_eq (p : ℕ) [Fact p.Prime] (n L : ℕ)
    {I : Type} [Fintype I] {t : ℕ} (w : Parity.Bits t → Test I) (y : I) :
    (Test.game p n L w y).tape = t + extra p n L := by
  change t + ReflectWord.slots (ZMod p) + 1 +
    WordGame.bits (2 * max (Test.bound p n L) 3) + 2 = _
  simp only [extra, Nat.add_assoc]

theorem tape (p : ℕ) [Fact p.Prime] (n L : ℕ) :
    ∃ D : ℕ, ∀ (I : Type) [Fintype I] (t : ℕ)
      (w : Parity.Bits t → Test I) (y : I), (Test.game p n L w y).tape ≤ t + D :=
  ⟨extra p n L, fun _ _ _ w y => (tape_eq p n L w y).le⟩

end PZK.TestCost
