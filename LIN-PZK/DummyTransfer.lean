import DummyNative
import DummyRestore

/-!
## Returning to the structural point estimates

If a moving letter happens to be the phase letter, use its small
Hamming length. For every other letter the sampled commutations
with the anchors apply. This switch is made pointwise in the sequence.
-/
noncomputable section
namespace PZK.Input.Index.Dummy
open LinearTest LinearTest.Parity LinearTest.Test LinearTest.Atom LinearTest.Internal
  Finset Filter Multiply
open scoped Classical BigOperators Topology
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2000000
set_option Elab.async false
local instance : Fintype template.Token := template.finite_token

section
variable {X : Type} [Fintype X] [DecidableEq X] {r : X → ℕ}

theorem comm_small (u v : Equiv.Perm (Pt r)) :
    disagreement (u * v) (v * u) ≤ 2 * ham v := by
  rw [Draw.disagreement_d,Draw.Plan.Roster.ham_d,two_mul]
  apply (Hamming.invariant.triangle _ u _).trans
  exact add_le_add
    (by simpa only [mul_one] using (Hamming.invariant.left u v 1).le)
    (by simpa only [one_mul] using ((Hamming.invariant.right u 1 v).trans
      (Hamming.invariant.symm 1 v)).le)

end

variable {H : Type} [Fintype H] {p : ℕ} [Fact p.Prime]
  (A : Hon.System 8 0 J H) (w : ℕ → Instance)

abbrev present := A.presentation (book w) 0

def Transport (p : ℕ) : Prop :=
  ∀ (j : ℕ → Names H),
    (∀ a ∈ Set.range Draw.choose,
      Commutes (present A w).v (fun i => .inl ((present A w).name i a))
        (fun i => .inl (j i))) →
    ∃ j' : ℕ → Names H, (∀ i, j i ≠ none → j' i = j i) ∧
      ∀ a ∈ Set.range Draw.choose,
        Commutes (kept A w p) (anchor w a) (fun i => incl (w i) (j' i))

theorem readout_of_reading (ht : Transport A w p) {R : ∀ i, Data H p (w i)}
    {l : Filter ℕ} {S : ∀ i, (structural (w i) A).Points p} {d : ℕ → ℝ}
    (h : Reading A w R l S d) :
    (present A w).Readout (fun i => restricted A (w i) (R i)) l S d := by
  refine PZK.Dummy.readout (present A w) (fun _ _ _ => rfl) h.positive
    h.dimension h.decay h.product h.signal (base A w S 0 h.fixed h.phase) ?_ ?_
  · intro a
    have eq (i : ℕ) : (present A w).name i a.val = Hon.extName a := by
      change Draw.reserveName A.time (H ⊕ Hon.Key (Hon.Outer 8 J H)) (empty (w i)) a.val = _
      rw [Draw.reserveName,dif_pos a.property]
      rfl
    simp only [eq]
    exact h.anchored a
  · intro j _ hj
    obtain ⟨j',he,hj'⟩ := ht j hj
    obtain ⟨b,hb,hcomm⟩ := h.comm j' hj'
    refine ⟨fun i => |b i| + 2 * ham ((S i).native none), ?_, ?_⟩
    · simpa only [abs_zero,mul_zero,add_zero] using hb.abs.add (h.phase.const_mul 2)
    intro i s
    by_cases hn : j i = none
    · rw [hn]
      exact (comm_small _ _).trans (le_add_of_nonneg_left (abs_nonneg _))
    · have hh := hcomm i s
      rw [he i hn] at hh
      exact hh.trans ((le_abs_self _).trans
        (le_add_of_nonneg_right (mul_nonneg (by norm_num) (ham_nonneg _))))

end PZK.Input.Index.Dummy
