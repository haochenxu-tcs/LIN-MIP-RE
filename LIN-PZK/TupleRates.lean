import TupleRead

/-!
# Fixed error budgets for tuple certificates

The same test bounds apply at every input size. Separate mean bounds
for all local subtests control the fraction of tuple locations where
the frequency recovery may fail.
-/

noncomputable section
namespace PZK.Tuple.Template
open LinearTest GateFit Finset
open scoped Classical BigOperators

variable {M : ℕ} [NeZero M] {ε ξ : ℝ}

private theorem chart_mono {T : Table M} {b : ZMod M → ℝ}
    (h : ChartTest ε T b) (he : ε ≤ ξ) : ChartTest ξ T b :=
  ⟨le_trans h.triple he,h.derivative.trans he,h.range⟩

private theorem wire_mono {T : Wire M} (h : WireTest ε T) (he : ε ≤ ξ) : WireTest ξ T :=
  ⟨h.triple.trans he,h.derivative.trans he,h.range,chart_mono h.X he,chart_mono h.Y he,
    chart_mono h.S he,h.sum.trans he,h.step.trans he⟩

private theorem gate_mono {α : Type} {u : α} {T : α → Wire M} {g : Registers.Gate α}
    (h : GateTest ε u T g) (he : ε ≤ ξ) : GateTest ξ u T g := by
  cases g with
  | mul _ _ _ =>
    obtain ⟨B,Q,h⟩ := h
    exact ⟨B,Q,le_trans h.X he,le_trans h.Y he,le_trans h.S he,h.rounded,
      h.sum.trans he,h.step.trans he,h.angle.trans he⟩
  | _ => exact le_trans h he

variable {n : ℕ} {P : (Fin n → ℕ) → Prop} (A : Template P)
variable {I : Type} {T : I → A.Reg → Wire M}

theorem relax {U : A.Reg → Wire M} (h : A.Joint ε U) (he : ε ≤ ξ)
    (hs : Probe.q ξ ≤ 1 / 10^6) : A.Joint ξ U :=
  ⟨⟨h.gates.hξ.trans he,hs,fun j => wire_mono (h.gates.wire j) he,
    ⟨h.gates.unit.lower,h.gates.unit.upper,h.gates.unit.power.trans he⟩,
    fun g hg => gate_mono (h.gates.gate g hg) he⟩,h.nested⟩

/-- Perfect grid witnesses give measured checks at any nonnegative
tolerance. All conditional inner errors vanish. -/
theorem honest_measurements {d : ℝ} {x : I → Fin n → ℕ}
    (h : A.Honest d x T) (i : I) (J : ℕ) (hξ : 0 ≤ ξ) :
    A.Measurements J ξ (T i) := by
  have ht := (h.gates i).tests
  refine ⟨hξ,fun j => wire_mono (ht.wire j) hξ,
    ⟨ht.unit.lower,ht.unit.upper,ht.unit.power.trans hξ⟩,
    fun g hg => gate_mono (ht.gate g hg) hξ,fun j => ?_⟩
  obtain ⟨_,_,_,hinner⟩ := h.nested
  obtain ⟨B,U,hr,hsh,hg⟩ := hinner i j
  refine ⟨B,U,fun _ _ => 0,hr,hsh,fun _ _ => le_rfl,fun _ => ?_,fun p _ => ?_⟩
  · simpa only [expect_const_zero] using hξ
  · rw [sum_const_zero]
    have hp := (hg p).2.tests
    exact ⟨hp.wire,hp.unit,hp.gate⟩

/-- If each fixed subtest has small mean conditional error over the
locations, almost all locations are jointly decodable. -/
theorem markov [Fintype I] {J K : ℕ} (e : I → Fin K → ℝ)
    (hn : ∀ i k, 0 ≤ e i k)
    (hm : ∀ k, (𝔼 i, e i k) ≤ ξ / (10000 * ((K : ℝ) + 1)))
    (ht : ∀ i, (∀ k, e i k ≤ ξ) → A.Measurements J ξ (T i))
    (hξ : 0 < ξ) (hs : ξ ≤ 1 / 10^16) (hj : J * ξ ≤ 1 / 10^22) :
    (𝔼 i, PZK.Carry.miss (A.Joint ξ (T i))) ≤ 1 / 10000 := by
  have bound (i : I) : ξ * PZK.Carry.miss (A.Joint ξ (T i)) ≤ ∑ k, e i k := by
    by_cases h : A.Joint ξ (T i)
    · rw [PZK.Carry.miss,if_pos h,mul_zero]
      exact sum_nonneg (fun k _ => hn i k)
    rw [PZK.Carry.miss,if_neg h,mul_one]
    have he : ¬∀ k, e i k ≤ ξ := fun hall => h (A.of_measurements (ht i hall) hs hj)
    obtain ⟨k,hk⟩ := not_forall.mp he
    exact (le_of_not_ge hk).trans (single_le_sum (fun k _ => hn i k) (mem_univ k))
  apply le_of_mul_le_mul_left _ hξ
  rw [mul_expect]
  apply (expect_le_expect (s := univ) (fun i _ => bound i)).trans
  rw [expect_sum_comm]
  apply (sum_le_sum (s := univ) (fun k _ => hm k)).trans
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_div_assoc]
  apply (div_le_iff₀ (by positivity)).mpr
  linarith

end PZK.Tuple.Template
