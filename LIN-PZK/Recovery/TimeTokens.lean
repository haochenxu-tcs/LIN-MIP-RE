import LinearTest.TableLaw

noncomputable section
namespace LinearTest.Time
open Table8 Finset
abbrev Tokens {k : ℕ} (H : PolyGate.Poly k) := Token H × Fin 101
def templateWidth := Draw.width (univ.image Table8.move)
end LinearTest.Time
