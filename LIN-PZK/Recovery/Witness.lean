import Recovery.Programs

/-! Integer witnesses for the actual padded draws. The threshold is
independent of the machine, witness size, padding and common period. -/
noncomputable section
namespace LinearTest.Recovery
open Finset Filter Draw Draw.Plan Draw.Plan.Presentation ChartsRecovery Table8 Reduction
open scoped BigOperators Classical Matrix Topology
set_option maxHeartbeats 1800000

theorem polynomial_iff (W : Universal) (i : ℕ) :
    halts i ↔ ∃ y : Fin W.k → ℕ, PolyGate.eval W.H i 0 y = 0 := by
  let n := i.log2 + 1
  have hn : 0 < n := Nat.succ_pos _
  let E : Draw.Residue n := i
  have he : E.val = i := by
    rw [show E = ↑i from rfl,ZMod.val_natCast,Nat.mod_eq_of_lt (Nat.lt_log2_self (n := i))]
  have hh := Run.dichotomy W.H (one_lt_pow₀ (by decide : 1 < 2) hn.ne') E.val_lt
  have hp := bit_dichotomy W.H hn E _ hh.1.mp hh.2.mp
  rw [he] at hp
  exact ⟨fun h => hp.1.mpr (W.yes _ h),
    fun h => by_contra fun hm => hp.2.mpr (W.no _ hm) h⟩

theorem decode_draw (W : Universal) (t : ℕ) (U : Type) [Fintype U]
    (i M : ℕ) [NeZero M]
    (f : Tape.Tables layout (padded t U (instancePlan W.H i)).target M)
    (h : joint layout (padded t U (instancePlan W.H i)).target M f ≤ 1/10^22) :
    (∃ y : Fin W.k → ℕ, PolyGate.eval W.H i 0 y = 0) ∧ halts i := by
  rw [padded_law] at h
  have hy := Table8.decode W.H (Nat.succ_pos i.log2) (i : ZMod (2^(i.log2+1))) f h
  rw [ZMod.val_natCast,Nat.mod_eq_of_lt (Nat.lt_log2_self (n := i))] at hy
  exact ⟨hy,(polynomial_iff W i).mpr hy⟩

theorem common_decode (W : Universal) (t : ℕ → ℕ) (U : Type) [Fintype U]
    {l : Filter ℕ} (e : ℕ → ℕ)
    (h : Common (machineFamily W.H t U ∘ e) layout l) :
    ∀ᶠ i in l, (∃ y : Fin W.k → ℕ, PolyGate.eval W.H (e i) 0 y = 0) ∧ halts (e i) := by
  obtain ⟨M,hM,f,hf⟩ := h
  filter_upwards [hf.eventually_lt_const (by norm_num : (0:ℝ) < 1/10^22)] with i hi
  exact decode_draw W (t (e i)) U (e i) (M i) (f i) hi.le

end LinearTest.Recovery
