import Advance.CanonRaw
import Advance.ClassScan

/-! The raw reduction on binary program strings is itself in the
finite-alphabet scanning model used for the lower inclusion. -/
noncomputable section
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 340000
set_option Elab.async false
namespace LinearTest.Time
open Reduction Table8
open scoped Classical

theorem marker_more (w : Word) {fuel : ℕ} (hn : 2*w.length+3 ≤ fuel) :
    marker.machine.eval fuel w =
      some (number (payload w),number (2^(w.length+1))) := by
  have h : (marker.output w).length + w.length + 2 ≤ fuel := by
    rw [marker_output,List.length_append]
    simp only [List.length_cons,List.length_nil]
    omega
  rw [Template.correct marker w _ h,marker_output,number_payload,number_power]
  simp [Template.mark]

namespace Clock
open Structural Language
theorem scans_of_device {p t k L b : ℕ} [Fact p.Prime] {I : Type} [Fintype I]
    (q : Device p t k L b I) (G : ℕ → Game.LCS)
    (hq : ∀ w : Word, ∃ h : ValidScanner q (payload w),
      Nonempty (Canon.Models (scanner q (payload w) h) (G (payload w)))) :
    Nonempty (Scans (G ∘ payload)) := by
  choose hv hm using hq
  have hlen (w : Word) : (payload w).log2+1 ≤ 1+60*w.length := by
    rw [payload_log2]
    omega
  exact ⟨⟨p,inferInstance,t,k,L,b,I,inferInstance,q,marker.machine,1,payload,
    (fun w => 2^(w.length+1)),fun w => marker_more w (by omega),marker_valid,hlen,hv,hm⟩⟩

variable {a : ℕ} {H : PolyGate.Poly a} {U : Type} [Fintype U]
    {A : Hon.System 8 (arity H) (Tokens H) U} {p : ℕ} [Fact p.Prime]
    {G : ℕ → Game.LCS}

theorem Raw.scans (h : Raw H A p G) : Nonempty (Scans (G ∘ payload)) := by
  obtain ⟨q,hq⟩ := h
  exact scans_of_device q G fun w => (hq w).2.2.2.1

theorem Raw.narrow (h : Raw H A p G) (har : ∀ i, Game.ArityFour (G i)) :
    Narrow (G ∘ payload) :=
  ⟨fun _ => har _,h.scans⟩

end Clock
end LinearTest.Time
