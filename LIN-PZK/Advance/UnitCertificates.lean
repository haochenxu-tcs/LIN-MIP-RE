import Advance.UnitDecode
import Recovery.Registers

/-! Same period, same bit tables, same fitted registers. The conversion
of these tables to integer certificates uses no halting implication. -/
noncomputable section
namespace LinearTest.Recovery
open Filter Draw Draw.Plan ChartsRecovery Table8 Arithmetic
open scoped Classical Topology
set_option maxHeartbeats 290000

variable (W : Universal) (t : ℕ → ℕ) (U : Type) [Fintype U] (e : ℕ → ℕ)
    {l : Filter ℕ}

def CertifiedTables (l : Filter ℕ) : Prop :=
  ∃ (M : ℕ → ℕ) (_ : ∀ i, NeZero (M i))
      (f : ∀ i, Tape.Tables layout (machineFamily W.H t U (e i)).target (M i)),
    Tendsto (fun i => joint layout (machineFamily W.H t U (e i)).target (M i) (f i))
      l (𝓝 0) ∧
    ∀ᶠ i in l,
      let P := Decoder.read W.H (e i) (f i)
      Decoder.Certified W.H (e i) P ∧ Certificate W (e i) (Decoder.wires P)

theorem certify_common (h : Common (machineFamily W.H t U ∘ e) layout l) :
    CertifiedTables W t U e l := by
  obtain ⟨M,hM,f,hf⟩ := h
  refine ⟨M,hM,f,hf,?_⟩
  filter_upwards [hf.eventually_lt_const (by norm_num : (0:ℝ) < 1/10^22)] with i hi
  have hc := Decoder.padded W.H (t (e i)) U (e i) (f i) hi.le
  exact ⟨hc,hc.integer,hc.code⟩

theorem common_certificates (h : Common (machineFamily W.H t U ∘ e) layout l) :
    ∀ᶠ i in l, ∃ z, Certificate W (e i) z := by
  obtain ⟨M,hM,f,hf,hw⟩ := certify_common W t U e h
  filter_upwards [hw] with i hi
  exact ⟨_,hi.2⟩

end LinearTest.Recovery
