import LinearTest.TableWrite
import LinearTest.RunRE
import LinearTest.DrawAttain

/-! # Perfect completeness and a uniform strict gap for the bit-table problem -/
noncomputable section
namespace LinearTest.Table8
open ChartsRecovery Chart Finset
open scoped Classical BigOperators

variable {k m M : ℕ} (H : PolyGate.Poly k) (hm : 0 < m) (E : Draw.Residue m)

def Yes (P : Draw.Plan 8 (arity H) Style) : Prop :=
  ∀ N : ℕ, 0 < N → ∃ (M : ℕ) (_ : NeZero M), 1024 ∣ M ∧ N ∣ M ∧
    ∃ f, P.Exact layout M f

def No (P : Draw.Plan 8 (arity H) Style) : Prop :=
  ∀ (M : ℕ) [NeZero M] (f : Tape.Tables layout P.target M),
    1/10^22 < joint layout P.target M f

theorem paint_perfect [NeZero M] (D : Run.Tables H (2^m) M)
    (hd : ∀ z, Run.accept D E.val z) :
    (plan H hm E).Exact layout M (paintBook H hm E (storeAll D)) := by
  intro a s z
  rw [paint_read,base_read]
  exact Run.perfect_at hd _ _

theorem yes (h : Run.Perfect H E.val (2^m)) : Yes H (plan H hm E) := by
  intro N hN
  obtain ⟨M,hM,h1,h2,D,hd⟩ := h N hN
  exact ⟨M,hM,h1,h2,_,paint_perfect H hm E D hd⟩

theorem read_failure [NeZero M] (f : Tape.Tables layout (plan H hm E).target M) :
    ∃ D : Run.Tables H (2^m) M,
      joint layout (plan H hm E).target M f = Run.rate (Run.acceptAt D E.val 0) := by
  obtain ⟨g,hg⟩ := program_law layout (view H) move hm E (decideAt H E) f
  exact ⟨_,hg.trans (table_law H g E)⟩

theorem no (h : Run.Rejects H E.val (2^m)) : No H (plan H hm E) := by
  intro M hM f
  obtain ⟨D,hd⟩ := read_failure H hm E f
  exact (h M D 0).trans_eq hd.symm

theorem decode [NeZero M] (f : Tape.Tables layout (plan H hm E).target M)
    (h : joint layout (plan H hm E).target M f ≤ 1/10^22) :
    ∃ y, PolyGate.eval H E.val 0 y = 0 := by
  obtain ⟨D,hd⟩ := read_failure H hm E f
  exact Run.decodeAt D _ 0 (one_lt_pow₀ (by decide) hm.ne') E.val_lt (hd.symm.le.trans h)

end LinearTest.Table8
