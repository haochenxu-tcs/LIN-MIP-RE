import InputTables
import TupleRates
import InputLanguage

/-! ## Extraction from averaged errors with fixed test counts

The parameters J and K bound the inner and outer test lists. They are
fixed as the program, period and group sizes vary. The same error
threshold works for all choices of the program and the internal grid.
-/
noncomputable section
namespace PZK.Input
open LinearTest Filter Finset
open scoped Topology BigOperators Classical
set_option maxHeartbeats 800000

def tolerance (J : ℕ) : ℝ := 1 / ((J+1 : ℝ)*10^22)
def threshold (J K : ℕ) : ℝ := tolerance J / (10000 * ((K:ℝ)+1))

theorem thresholds (J K : ℕ) :
    0 < tolerance J ∧ tolerance J ≤ 1 / 10^16 ∧ (J : ℝ) * tolerance J ≤ 1 / 10^22 ∧
    0 < threshold J K ∧ threshold J K ≤ tolerance J / 10000 := by
  have hp : 0 < tolerance J := by unfold tolerance; positivity
  refine ⟨hp,?_,?_,?_,?_⟩
  · apply one_div_le_one_div_of_le (by norm_num)
    linarith [Nat.cast_nonneg (α := ℝ) J]
  · rw [tolerance, ← mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  · unfold threshold; positivity
  · apply div_le_div_of_nonneg_left hp.le (by norm_num)
    linarith [Nat.cast_nonneg (α := ℝ) K]

/-- Success on the fixed list of primitive checks implies the local gate
and inner-measurement inequalities at a position. No bound on any
individual position error is required in the mean-error hypothesis. -/
structure Measured (w : Instance) {M : ℕ} [NeZero M] (a : Tables w.L M)
    (J K : ℕ) (e : ℝ) : Prop where
  shared : a.Shared w.E
  local_tests : ∃ err : Fin (w.L^8) → Fin K → ℝ, (∀ i k, 0 ≤ err i k) ∧
    (∀ k, (𝔼 i, err i k) ≤ e) ∧
    ∀ i, (∀ k, err i k ≤ tolerance J) → template.Measurements J (tolerance J) (a.T i)
  uniform_add : Carry.addProbeError a.Z a.B id ≤ e
  output_add : ∀ i, Carry.addProbeError a.Z a.B (fun j => letter w.E j i) ≤ e
  increment : Carry.incProbeError a.Z a.U a.B ≤ e

variable {J K : ℕ} {e : ℝ} {w : Instance} {M : ℕ} [NeZero M] {a : Tables w.L M}

theorem measured_of_exact (h : a.Exact w.E) (J K : ℕ) : Measured w a J K 0 := by
  obtain ⟨_,_,ht⟩ := h.honest
  exact ⟨h.shared,⟨fun _ _ => 0,fun _ _ => le_rfl,fun _ => by simp,fun i _ =>
    template.honest_measurements ht i J (thresholds J K).1.le⟩,h.uniform_add.le,
    fun i => (h.output_add i).le,h.increment.le⟩

theorem Measured.accurate (h : Measured w a J K e) (he : e ≤ threshold J K) :
    a.Accurate w.E (tolerance J) := by
  obtain ⟨hp,hs,hj,_,hb⟩ := thresholds J K
  obtain ⟨err,hn,hm,ht⟩ := h.local_tests
  exact ⟨h.shared,hp,hs,template.markov err hn (fun k => (hm k).trans he) ht hp hs hj,
    h.uniform_add.trans (he.trans hb),fun i => (h.output_add i).trans (he.trans hb),
    h.increment.trans (he.trans hb)⟩

theorem Measured.sound (h : Measured w a J K e) (he : e ≤ threshold J K) : Halt w.E :=
  (a.sound w.E _ w.large w.bound' (h.accurate he)).1

def realizable (w : Instance) (J K : ℕ) (e : ℝ) : Prop :=
  ∃ (M : ℕ) (_ : NeZero M) (a : Tables w.L M), Measured w a J K e

theorem complete (w : Instance) (h : Halt w.E) (N : ℕ) (hN : 0 < N) :
    ∃ (M : ℕ) (_ : NeZero M) (a : Tables w.L M), 1024 ∣ M ∧ N ∣ M ∧ a.Exact w.E :=
  Tables.complete w.E w.large w.bound' h hN

theorem recover (h : realizable w J K e) (he : e ≤ threshold J K) : Halt w.E := by
  obtain ⟨_,_,_,h⟩ := h
  exact h.sound he

theorem zero_iff (w : Instance) (J K : ℕ) :
    realizable w J K 0 ↔ Halt w.E := by
  refine ⟨fun h => recover h (thresholds J K).2.2.2.1.le,fun h => ?_⟩
  obtain ⟨M,hM,a,_,_,ha⟩ := complete w h 1 (by decide)
  exact ⟨M,hM,a,measured_of_exact ha J K⟩

theorem eventual {u : ℕ → Instance} {err : ℕ → ℝ}
    (ht : Tendsto err atTop (𝓝 0)) (h : ∀ᶠ i in atTop, realizable (u i) J K (err i)) :
    ∀ᶠ i in atTop, Halt (u i).E := by
  filter_upwards [h,ht.eventually (gt_mem_nhds (thresholds J K).2.2.2.1)]
    with i hi he using recover hi he.le

/-- The quantification over the language precedes all inputs. For each
language the same program and the same address bound apply at every input. -/
theorem characterize (J K : ℕ) {A : Word → Prop} (h : REPred A) :
    ∃ (f : Word → Instance) (C : ℝ), 0 < C ∧
      Primrec (fun x => (f x).E) ∧ Primrec (fun x => (f x).m) ∧
      (∀ x, 2 ≤ x.length → (Address.count (f x).m : ℝ) ≤ C * scale x.length) ∧
      (∀ x, A x → ∀ N, 0 < N → ∃ (M : ℕ) (_ : NeZero M) (a : Tables (f x).L M),
        1024 ∣ M ∧ N ∣ M ∧ a.Exact (f x).E ∧ Measured (f x) a J K 0) ∧
      (∀ x e, ¬ A x → realizable (f x) J K e → threshold J K < e) := by
  obtain ⟨f,hf,hm,_,hh,C,hC,hc⟩ := language h
  refine ⟨f,C,hC,hf,hm,hc,fun x hx N hN => ?_,fun x e hx he => ?_⟩
  · obtain ⟨M,hM,a,h1,h2,ha⟩ := complete _ ((hh x).mp hx) N hN
    exact ⟨M,hM,a,h1,h2,ha,measured_of_exact ha J K⟩
  · exact lt_of_not_ge (fun hle => hx ((hh x).mpr (recover he hle)))

end PZK.Input
