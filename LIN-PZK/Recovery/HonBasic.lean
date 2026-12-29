import Recovery.HonGuards

noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000
namespace LinearTest.Hon
open Draw Test Words BitGame SemidirectProduct ChartsRecovery
open scoped Classical

variable {r k : ℕ} {O J H : Type} [Fintype J] [Fintype H]

def basic (k p : ℕ) (σ : J → Shape r) (H : Type) [Fintype H] [Add H] :
    System r k J H :=
  both (both (both (order r k p J H) (both (fixed r k J H) (colors r k J H)))
        (both (splitChart r k J H) (guards k H σ)))
    (both (both (bitOrder r k J H) (bitComm r k J H))
        (both (additions r k J H) (differences r k J H)))

theorem basic_valid [Add H] (B : Family r k O J) (i : ℕ) (V : O → Shape r)
    (M p : ℕ) [Fact p.Prime] (f : (B.plan i).HonestTable V M)
    (T : Three → H → Ent (B.plan i) M p) (σ : J → Shape r)
    (hσ : ∀ j, V ((B.plan i).ty (B.e i j,0)) = σ j)
    (hT : ∀ a h u, T a (h+u) = T a h + T a u) :
    (basic k p σ H).Valid B i V M p f T := by
  unfold basic
  repeat' apply both_valid
  · exact order_valid _ _ _ _ _ _ _
  · exact fixed_valid _ _ _ _ _ _ _
  · exact colors_valid _ _ _ _ _ _ _
  · exact split_valid _ _ _ _ _ _ _
  · exact guards_valid _ _ _ _ _ _ _ _ hσ
  · exact bitOrder_valid _ _ _ _ _ _ _
  · exact bitComm_valid _ _ _ _ _ _ _
  · exact additions_valid _ _ _ _ _ _ _ hT
  · exact differences_valid _ _ _ _ _ _ _

end LinearTest.Hon
