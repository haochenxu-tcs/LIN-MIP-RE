import LinearTest.GateFit

/-!
# Tables for an honest register

The same circular probe is used at all three inputs. Real lift bins
are signed and rounded without reduction modulo one.
-/

noncomputable section
namespace LinearTest.HonestGate

open Coefficient (mesh probe)
open Valuation (Charts Reports)

def signedBin (x : ℝ) : ℝ := (round (x * mesh) : ℝ) / mesh

def lift (w : ℝ) {M : ℕ} (n : ZMod M) : ℝ :=
  (n.val : ℝ) * w - round ((n.val : ℝ) * w)

def charts (M : ℕ) (w : ℝ) : Charts M ℝ :=
  ⟨lift w, lift w, lift w⟩

def bins (M : ℕ) (w : ℝ) : Charts M ℝ :=
  let b : ZMod M → ℝ := fun n => signedBin (lift w n)
  ⟨b,b,b⟩

def triple (M : ℕ) (w : ℝ) : GateFit.Triple M :=
  ⟨probe w, probe w, probe w⟩

def tables (M : ℕ) (v : ZMod M → ℝ) : Charts M (GateFit.Triple M) :=
  let t := fun n => triple M (v n)
  ⟨t,t,t⟩

def wire (M : ℕ) (w : ℝ) : GateFit.Wire M :=
  ⟨triple M w, signedBin w, tables M (lift w), bins M w⟩

def reports (M : ℕ) [NeZero M] (u i : ℝ) : Reports M :=
  ⟨fun p => (round (Valuation.sumCarry (charts M u) p.1 p.2),
            round (Valuation.sumCarry (charts M i) p.1 p.2)),
    fun n => (round (Valuation.stepCarry (charts M u) u n),
              round (Valuation.stepCarry (charts M i) i n))⟩

end LinearTest.HonestGate
