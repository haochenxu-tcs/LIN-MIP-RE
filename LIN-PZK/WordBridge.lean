import TestCompiler
import InputPlan
import OnNames

/-!
# Compact games from indexed word tests

The test lengths and sparsity coefficient are fixed before the choice of
program. Neither the cardinality of the external group nor that of the
original sampling tape is included in the additive overhead.
-/
noncomputable section
namespace PZK.Input.Index
open LinearTest LinearTest.Parity LinearTest.ChartsRecovery LinearTest.Table8
  Transducer Nat.Partrec Game
open scoped Classical
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 8192
local instance : Fintype template.Token := template.finite_token

structure Suite (H : Type) (n L : ℕ) where
  t : Instance → ℕ
  v : ∀ w, Bits (t w) → Test (IndexedTape.Letter Key (Group w) H)
  bounded : ∀ w z, Test.Bounded n L (v w z)
  sparse : ∃ C : ℕ, 0 < C ∧ ∀ w, TestResample.m (v w) ≤ C * Address.count w.m

namespace Suite
variable {H : Type} {n L : ℕ} (D : Suite H n L) [Fintype H]
  (p : ℕ) [Fact p.Prime]

def parity (w : Instance) := TestResample.game p n L (D.v w) none

def family (c : Code) : Family := fun x => D.parity p (instanceOfCode c x)

theorem four (c : Code) (x) : ArityFour (D.family p c x) :=
  TestResample.four _ _ _ _ _

theorem short (c : Code) : ShortTape (D.family p c) := by
  obtain ⟨K,hK,hb⟩ := D.sparse
  obtain ⟨C,hC,hc⟩ := count_code c
  have hk : 0 < (K:ℝ) := by exact_mod_cast hK
  refine ⟨Real.logb 2 (K*C) + 2 + TestCost.extra p n L,fun x hx => ?_⟩
  let w := instanceOfCode c x
  refine TestResample.sharp_tape p n L (D.v w) none hx (mul_pos hk hC) ?_
  rw [mul_assoc]
  exact le_trans (by exact_mod_cast hb w) (mul_le_mul_of_nonneg_left (hc x hx) hk.le)

end Suite

def maskSuite (H : Type) (p : ℕ) :
    Suite H (width*101) (BitGame.width p (Draw.width IndexedTape.shifts+1)) where
  t w := random w + width*101
  v w := masks w H p
  bounded w := mask_width w H p
  sparse := ⟨16 * 2^(width*101),by positivity,fun w => mask_support w H p⟩

theorem mask_perfect (H : Type) [Fintype H] (p : ℕ) [Fact p.Prime]
    (h2 : (2 : ZMod p) ≠ 0) (w : Instance) (hw : Halt w.E) :
    attained ((maskSuite H p).parity p w) := by
  obtain ⟨M,i,f,_,_,hf⟩ := perfect w hw 1 one_pos
  exact (plan w).compact_attained p h2 f (fun _ _ => 0) (masks w H p)
    (mask_width w H p) (fun _ => (plan w).honest_query p f _ hf _ _)

end PZK.Input.Index
