import LinearTest.ArithmeticSound
import LinearTest.NestedGrid
import LinearTest.ExternalHonest
import LinearTest.DiophGate

/-!
# Exact finite-grid witnesses and robust decoding of the same circuit

For a given integer polynomial, the gate list depends only on its syntax.
Its solution at the code E and endpoint zero is equivalent both to the
existence of perfect grid tests and to the existence of sufficiently accurate
measured tests. The external modulus need only satisfy 1 < L and E < L.
-/

noncomputable section
namespace LinearTest.Arithmetic
open InnerReadout HonestGate Coefficient

variable {k M L E : ℕ} [NeZero M] [NeZero L] {H : PolyGate.Poly k}

def ExactInner (A D : GateFit.Wire M) (one root scale : GateFit.Wire M) : Prop :=
  ∃ (B : Valuation.Reports M) (U : Inner M),
    Carry.Rounding B A.b D.b A.a D.a ∧ Nonempty (Sharing U) ∧
    ∀ p, (U p .unit = one ∧ U p .root = root ∧ U p .scale = scale) ∧
      GridTests (Registers.compile (NestedGate.circuit (B.sum p) (B.step p.1))) .unit (U p)

theorem ExactInner.measured {A D one root scale : GateFit.Wire M}
    (h : ExactInner A D one root scale) : NestedChecks A D := by
  obtain ⟨B,U,hr,hs,hg⟩ := h
  refine ⟨B,U,fun _ => 0,hr,hs,fun _ => le_rfl,?_,fun p _ => ?_⟩
  · simp only [Finset.sum_const_zero]
    positivity
  · have ht := (hg p).2.tests
    exact ⟨ht.wire,ht.unit,ht.gate⟩

/-- A single coloring gives the reported data at every external base.
Both arithmetic probes have no external argument. -/
def ExactExternal (L E : ℕ) [NeZero L] (D Y : GateFit.Wire M) : Prop :=
  ∃ (F : ZMod L → ZMod M → ℝ) (Z : ZMod M → ℝ) (B : ZMod L → ℝ),
    (∀ s t, OnGrid (F s t)) ∧ (∀ t, OnGrid (Z t)) ∧
    (∀ s, ∃ k : ℤ, 0 ≤ k ∧ k ≤ 8 ∧ B s = k / (8:ℝ)) ∧
    ∀ s, ∃ W : ExternalFit.Tests L E 0 D.W.f Y.W.f,
      W.F = (fun a => F (s+a)) ∧ W.Fu = W.F ∧ W.Ftu = W.F ∧
      W.Z = Z ∧ W.Zu = Z ∧ W.Ztu = Z ∧ W.c = ExternalFit.labelOffset (fun a => B (s+a))

structure GridJoint (H : PolyGate.Poly k) (L E : ℕ) [NeZero L]
    (P : Reg H → GateFit.Wire M) : Prop where
  gates : GridTests (Circuit H) .unit P
  nested : ∃ one root scale, ∀ i, ExactInner (P (.old i)) (P .scale) one root scale
  external : ExactExternal L E (P .scale) (P (.old (PolyGate.code H)))

theorem GridJoint.measured {P : Reg H → GateFit.Wire M} (h : GridJoint H L E P) :
    Joint H L E 0 P := by
  obtain ⟨_,_,_,hn⟩ := h.nested
  obtain ⟨_,_,_,_,_,_,he⟩ := h.external
  obtain ⟨w,_⟩ := he 0
  exact ⟨h.gates.tests,fun i => (hn i).measured,⟨w⟩⟩

omit [NeZero M] in
theorem construct (hL : 1 < L) (hE : E < L) (hy : ∃ y, PolyGate.eval H E 0 y = 0)
    {N : ℕ} (hN : 0 < N) :
    ∃ (M : ℕ) (_ : NeZero M), 1024 ∣ M ∧ N ∣ M ∧
      ∃ P : Reg H → GateFit.Wire M, GridJoint H L E P := by
  classical
  obtain ⟨r,hr,hb,hd,hu,hs,hc,hi⟩ := (PolyGate.bounded_iff H E L).mp hy
  obtain ⟨M,hM,h0,hN',hf,hg,a,U,_,_,hn⟩ :=
    NestedGate.full_grid (j := fun i => .old i) hr hu
      (fun i => (hb i).trans (by norm_num)) hd.ne' hi hN
  refine ⟨M,hM,h0,hN',_,hg,?_,?_⟩
  · refine ⟨wire M (1/1024), wire M ((a : ℝ)/1024),
      wire M (((2 - a*a : ℚ) : ℝ) / 1024), fun i => ?_⟩
    obtain ⟨⟨hrd,hsh,_,haux⟩,ht⟩ := hn i
    exact ⟨_,U i,hrd,hsh,fun p => ⟨haux p,ht p⟩⟩
  · let d : ℝ := (r .scale : ℝ) / 1024
    have hd' : 0 < d := div_pos (by exact_mod_cast hd) (by norm_num)
    have he : (r (.old (PolyGate.code H)) : ℝ) / 1024 = E * d := by
      rw [hc,Rat.cast_mul,Rat.cast_natCast,mul_div_assoc]
    refine ⟨fun s => color d s,probe ((L : ℝ) * d),coarse,
      fun _ _ => bin_grid _,fun _ => bin_grid _,fun s => coarse_valid s,fun s => ?_⟩
    exact ⟨ExternalHonest.testsAt hL hE he hd' hs (hf .scale) s,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

omit [NeZero M] in
theorem grid_iff (H : PolyGate.Poly k) (hL : 1 < L) (hE : E < L) :
    (∃ y, PolyGate.eval H E 0 y = 0) ↔
      ∃ (M : ℕ) (_ : NeZero M) (P : Reg H → GateFit.Wire M), GridJoint H L E P := by
  constructor
  · intro h
    obtain ⟨M,hM,_,_,P,hP⟩ := construct hL hE h (N := 1) (by decide)
    exact ⟨M,hM,P,hP⟩
  · rintro ⟨M,hM,P,hP⟩
    exact recover hL hE hP.measured

omit [NeZero M] in
theorem measured_iff (H : PolyGate.Poly k) (hL : 1 < L) (hE : E < L) :
    (∃ y, PolyGate.eval H E 0 y = 0) ↔
      ∃ (M : ℕ) (_ : NeZero M) (ξ : ℝ) (P : Reg H → GateFit.Wire M), Joint H L E ξ P := by
  constructor
  · intro h
    obtain ⟨M,hM,P,hP⟩ := (grid_iff H hL hE).mp h
    exact ⟨M,hM,0,P,hP.measured⟩
  · rintro ⟨M,hM,ξ,P,hP⟩
    exact recover hL hE hP

/- Fixed finite syntax uniform in both E and the admissible external modulus. -/
omit [NeZero M] [NeZero L] in
theorem dioph_tables (R : ℕ → Prop) (h : Dioph {v : Unit → ℕ | R (v ())}) :
    ∃ k, ∃ H : PolyGate.Poly k, ∀ E L : ℕ, ∀ [NeZero L], 1 < L → E < L →
      (R E ↔ ∃ (M : ℕ) (_ : NeZero M) (P : Reg H → GateFit.Wire M), GridJoint H L E P) ∧
      (R E ↔ ∃ (M : ℕ) (_ : NeZero M) (ξ : ℝ) (P : Reg H → GateFit.Wire M), Joint H L E ξ P) := by
  obtain ⟨k,H,hH⟩ := PolyGate.of_dioph_unary R h
  exact ⟨k,H,fun E _ _ hL hE =>
    ⟨(hH E).trans (grid_iff H hL hE),(hH E).trans (measured_iff H hL hE)⟩⟩

end LinearTest.Arithmetic
