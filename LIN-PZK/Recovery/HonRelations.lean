import Recovery.HonReadout

/-! # Hamming limits for the fixed sampler over arbitrary machine sequences

These lemmas work directly at the point readout for a matrix sequence.
The sequence of instance indices may be constant or tend to infinity.
The same finite data and the same filter are used for every relation.
-/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 360000
namespace LinearTest.Hon
open Draw Test Words BitGame ChartsRecovery Parity Filter Atom
open scoped Classical Topology

variable {r k p : ℕ} {O J H : Type} [Fintype J] [Fintype H]

def Family.along (B : Family r k O J) (e : ℕ → ℕ) : Family r k O J where
  plan i := B.plan (e i)
  e i := B.e (e i)
  zero i := B.zero (e i)

namespace System
variable (A : System r k J H) (B : Family r k O J) (ℓ : ℕ) [Fact p.Prime]
    {l : Filter ℕ} {R : Plan.Presentation.MatrixData (A.pad B) p}
    {S : ∀ i, (A.pad B i).Points p} {d : ℕ → ℝ}
    (hs : (A.presentation B ℓ).Readout R l S d)

def letters (S : ∀ i, (A.pad B i).Points p) (i : ℕ) (a : Native r J H) :=
  (S i).native (translate (B.e i) a)

def runWord (S : ∀ i, (A.pad B i).Points p) (i : ℕ) (w : W (Native r J H)) :=
  word (orient (A.letters B S i)) w

theorem hamming_cancel {X : Type} [Fintype X] (a b : Equiv.Perm X) :
    Hamming.d (a*b⁻¹) 1 = Hamming.d a b := by
  rw [← Hamming.invariant.right b,inv_mul_cancel_right,one_mul]

include hs

theorem relation_limit {u v : W (Native r J H)} (h : A.Has (.raw (rel u v))) :
    Tendsto (fun i => Hamming.d (A.runWord B S i u) (A.runWord B S i v)) l (𝓝 0) := by
  have ht := A.word_limit B ℓ hs h
  simp only [rel,MarkerWord.append,inv_eval,hamming_cancel] at ht
  exact ht

theorem comm_limit {u : W (Native r J H)} {a : Native r J H}
    (h : A.Has (.raw (commuteWord u a))) :
    Tendsto (fun i => Hamming.d
      (A.runWord B S i u * A.letters B S i a)
      (A.letters B S i a * A.runWord B S i u)) l (𝓝 0) := by
  have ht := A.relation_limit B ℓ hs (u:=u ++ single a) (v:=single a ++ u) h
  simpa only [runWord,MarkerWord.append,eval_single] using ht

theorem second_limit {a b : Native r J H}
    (h : A.Has (.second (single a) (single b))) :
    Tendsto (fun i => failure (Affine.delta (MonoidHom.id _) (A.letters B S i a)
      (Affine.delta (MonoidHom.id _) (A.letters B S i b)
        (liftColor (S i).dim (S i).f)))) l (𝓝 0) := by
  obtain ⟨x,hx⟩ := h
  have ht := (A.roster B).case_limit (A.check B ℓ) hs (fun _ => .inr (.inr x))
  apply ht.congr'
  filter_upwards with i
  change pointLoss _ _ _ (promote _ (send (translate (B.e i)) (A.extra x))) = _
  rw [hx,promote_send]
  simp only [send,pointLoss,rename_eval,eval_single]
  rfl

end System
end LinearTest.Hon
