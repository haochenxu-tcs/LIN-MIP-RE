import LinearTest.RunExactCircuit

/-! # Realizing the sharing constraints by actual common scalar tables -/
noncomputable section
namespace LinearTest.Run
open Arithmetic GateFit
open InnerReadout (Inner Sharing Port)

variable {M : ℕ} [NeZero M] {P R : Register M} {U : Inner M}

def encodeNested (hs : Sharing U) (Q : ∀ z, Fin (branch P R z).length → Corr M) :
    Nested P R where
  d := encRaw hs.d
  V := encRaw hs.V
  X := ⟨encRaw ∘ hs.X.x,encRaw ∘ hs.X.y,encRaw ∘ hs.X.s⟩
  table z i := encReg (U z i)
  Q := Q

omit [NeZero M] in
theorem raw_shared (hs : Sharing U) (Q : ∀ z, Fin (branch P R z).length → Corr M)
    (z : Pair M) (i : Port) :
    (encodeNested hs Q).raw z i = encRaw (InnerReadout.sample (U z i)) := by
  cases i with
  | old j =>
    cases j <;> simp only [Nested.raw,encodeNested,Function.comp_apply,hs.v,hs.x,hs.y,hs.s,hs.w]
      <;> rfl
  | scale => simp only [Nested.raw,encodeNested,hs.scale]
  | _ => rfl

omit [NeZero M] in
theorem reg_shared (hs : Sharing U) (Q : ∀ z, Fin (branch P R z).length → Corr M)
    (z : Pair M) : (encodeNested hs Q).reg z = fun i => encReg (U z i) := by
  funext i
  rw [Nested.reg,raw_shared]
  rfl

theorem exact_nested {one root scale : GateFit.Wire M}
    (hp : WireTest 0 P.read) (hr : WireTest 0 R.read)
    (h : ExactInner P.read R.read one root scale) :
    ∃ D : Nested P R, ∀ z t, nestedTest D z t := by
  obtain ⟨B,U,hb,⟨hs⟩,hw⟩ := h
  have he := reports_eq hp hr hb
  subst B
  have hc (z : Pair M) : HonestGate.GridTests (branch P R z) .unit (U z) := (hw z).2
  choose Q hQ using fun z => exact_encoded (hc z)
  refine ⟨encodeNested hs Q,fun z t => ?_⟩
  rw [nestedTest,reg_shared]
  exact hQ z t

end LinearTest.Run
