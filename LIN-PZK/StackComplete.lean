import StrictMachines
import StrictPublic
import StackBridge

/-! The original stack-only statements, with a common soundness threshold.
    No implementation hypothesis occurs in the two final theorem types. -/
noncomputable section
open LinearTest PZK.Input.Index
open scoped Classical
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 8192
set_option Elab.async false
local instance stackToken : Fintype PZK.Input.template.Token := PZK.Input.template.finite_token
attribute [local irreducible] Hon.System.time Hon.System.span Hon.Generate.concrete
  Hon.Generate.directionMap

theorem Strict.programAccess (V : PZK.Compiled.Program) :
    PZK.CountAccess.Access V.source.family := by
  have t : Strict.FieldsPT V.source.family :=
    Strict.Native.fields (V:=V) (Strict.nativeAccess V)
  have hr : ∀ x, (V.source.family x).rows = 2^(V.source.family x).tape := fun _ => rfl
  have hb : PZK.Binary.Bounded (fun x => (V.source.family x).rows) := by
    simp only [hr]
    exact V.count_bound
  exact Strict.machines t V.source.width hr hb

/-- Every choice of valid parameters admits all five stack routines. -/
theorem Strict.access (P : Parameters) (c : Nat.Partrec.Code) :
    PZK.CountAccess.Access (P.typed c).family :=
  Strict.programAccess (PZK.Compiled.Program.mk P c)

theorem Strict.uniform (P : Parameters) (c : Nat.Partrec.Code) :
    PZK.Uniform (P.typed c).family :=
  PZK.CountAccess.typed_uniform P c (Strict.access P c)

theorem Fast.stackTarget : Fast.StackTarget := by
  obtain ⟨P⟩ := Parameters.exists_params
  exact ⟨P,Strict.access P⟩

theorem Strict.shortTape : PZK.ShortTapeLower :=
  Fast.stack_short Fast.stackTarget

theorem PZK.theorem_10_1 : PZK.Theorem10_1 :=
  PZK.theorem_10_1_of_short_tape Strict.shortTape

theorem LIN91.theorem_9_1 : LIN91.Theorem9_1 :=
  LIN91.theorem_9_1_of_10_1 PZK.theorem_10_1

theorem Strict.simultaneous :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧ LIN91.LIN4Log s = PZK.RE ∧
      LIN91.LIN4 s = PZK.RE ∧ LIN91.LIN s = PZK.RE ∧ PZK.PZKLog s = PZK.RE ∧
      ∀ L ∈ PZK.RE, LIN91.Precise s L ∧ PZK.Precise s L := by
  obtain ⟨s,hp,hs,hz,p⟩ := PZK.theorem_10_1
  have q : ∀ L ∈ PZK.RE, LIN91.Precise s L :=
    fun L hL => LIN91.forget_simulation (p L hL)
  obtain ⟨a,b,c⟩ := LIN91.standard.equalities (s:=s)
    (fun L hL => LIN91.precise_in_log (q L hL)) (LIN91.upper hs)
  exact ⟨s,hp,hs,a,b,c,hz,fun L hL => ⟨q L hL,p L hL⟩⟩

theorem Strict.complete : LIN91.Theorem9_1 ∧ PZK.Theorem10_1 :=
  ⟨LIN91.theorem_9_1,PZK.theorem_10_1⟩

