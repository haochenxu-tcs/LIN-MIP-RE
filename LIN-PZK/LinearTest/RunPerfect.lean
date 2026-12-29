import LinearTest.RunExactNested
import LinearTest.RunExactExternal

/-! # Perfect completeness of the executable arithmetic experiment
The translation preserves every grid entry of the outer wires. It does
not enlarge the period, change the external code, or require a choice of
favorable roots. Every external base works for the same tables.
-/
noncomputable section
namespace LinearTest.Run
open Arithmetic

variable {k M L E : ℕ} [NeZero M] [NeZero L] {H : PolyGate.Poly k}

theorem grid_to_tables {P : Reg H → GateFit.Wire M} (h : GridJoint H L E P) :
    ∃ D : Tables H L M, (∀ i, (D.P i).read = P i) ∧ ∀ z, accept D E z := by
  let A := fun i => encReg (P i)
  have hr (i) : (A i).read = P i := reg_rt (h.gates.wires i)
  have hg : GridJoint H L E (fun i => (A i).read) := (funext hr).symm ▸ h
  obtain ⟨Q,hQ⟩ := exact_check (P := A) hg.gates
  obtain ⟨one,root,scale,hn⟩ := hg.nested
  choose U hU using fun i => exact_nested (P := A (.old i)) (R := A .scale)
    (hg.gates.tests.wire _) (hg.gates.tests.wire _) (hn i)
  obtain ⟨W,hW⟩ := exact_external (A .scale) (A (.old (PolyGate.code H))) hg.external
  let D : Tables H L M := ⟨A,Q,U,W⟩
  refine ⟨D,hr,fun z => ?_⟩
  simp only [accept,allB,List.all_cons,List.all_nil,id_eq,Bool.and_eq_true,and_true,decide_eq_true_eq]
  exact ⟨hQ _,fun i => hU i _ _,hW _ _⟩

omit [NeZero L] in
theorem perfect_at {D : Tables H L M} (h : ∀ z, accept D E z) (s : ZMod L) :
    ∀ z, acceptAt D E s z := fun z => h ((s,z.1),z.2)

theorem zero_rate {X : Type} [Fintype X] {c : X → Bool} (h : ∀ x, c x) :
    rate c = 0 := by
  simp [rate,Probe.bad,h]

theorem all_to_zero {D : Tables H L M} (h : ∀ z, accept D E z) (s : ZMod L) :
    rate (acceptAt D E s) = 0 := zero_rate (perfect_at h s)

omit [NeZero M] in
theorem complete (hL : 1 < L) (hE : E < L) (hy : ∃ y, PolyGate.eval H E 0 y = 0)
    {N : ℕ} (hN : 0 < N) :
    ∃ (M : ℕ) (_ : NeZero M), 1024 ∣ M ∧ N ∣ M ∧
      ∃ D : Tables H L M, ∀ z, accept D E z := by
  obtain ⟨M,hM,h₁,h₂,P,hP⟩ := Arithmetic.construct hL hE hy hN
  obtain ⟨D,_,hd⟩ := grid_to_tables hP
  exact ⟨M,hM,h₁,h₂,D,hd⟩

omit [NeZero M] in
theorem exact_iff (H : PolyGate.Poly k) (hL : 1 < L) (hE : E < L) :
    (∃ y, PolyGate.eval H E 0 y = 0) ↔
      ∃ (M : ℕ) (_ : NeZero M) (D : Tables H L M), ∀ z, accept D E z := by
  constructor
  · intro hy
    obtain ⟨M,hM,_,_,D,hd⟩ := complete hL hE hy (by decide : 0 < 1)
    exact ⟨M,hM,D,hd⟩
  · rintro ⟨M,hM,D,hd⟩
    exact decode D E hL hE ((zero_rate hd).trans_le (by norm_num))

omit [NeZero M] in
theorem robust_iff (H : PolyGate.Poly k) (hL : 1 < L) (hE : E < L) (s : ZMod L) :
    (∃ y, PolyGate.eval H E 0 y = 0) ↔
      ∃ (M : ℕ) (_ : NeZero M) (D : Tables H L M), rate (acceptAt D E s) ≤ 1/10^22 := by
  constructor
  · intro hy
    obtain ⟨M,hM,D,hd⟩ := (exact_iff H hL hE).mp hy
    exact ⟨M,hM,D,(all_to_zero hd s).trans_le (by norm_num)⟩
  · rintro ⟨M,hM,D,hd⟩
    exact decodeAt D E s hL hE hd

end LinearTest.Run
