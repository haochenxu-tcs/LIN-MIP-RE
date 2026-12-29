import Complete
import CountAccess

/-!
# Relation to the older stack-only statement in Statement.lean

The main theorems in Complete do not rely on this file. This file isolates
the additional code-generation requirement if the target is specifically
the earlier finite-control machine type. In that type only five access
routines need to be implemented. Rows and variables are derived.
-/
noncomputable section
namespace Fast
open LinearTest Game PZK PZK.Input.Index
open scoped Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option Elab.async false
local instance bridgeToken : Fintype PZK.Input.template.Token := PZK.Input.template.finite_token
attribute [local irreducible] Hon.System.time Hon.System.span Hon.Generate.concrete
  Hon.Generate.directionMap

/-- All the short-tape hypotheses with the bounded-program implementation. -/
theorem short_source :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧ ∀ L ∈ PZK.RE, ∃ V : PZK.Compiled.Program,
      FieldsPT V.source.family ∧ (∀ x, ArityFour (V.source.family x)) ∧
      ShortTape V.source.family ∧
      (∀ x, L x → attained (V.source.family x)) ∧
      (∀ x, ¬ L x → value (V.source.family x) ≤ s) := by
  obtain ⟨P⟩ := Parameters.exists_params
  obtain ⟨s,hp,hs,hn⟩ := P.gap
  refine ⟨s,hp,hs,fun L hL => ?_⟩
  rw [← languages] at hL
  obtain ⟨c,rfl⟩ := hL
  let V := PZK.Compiled.Program.mk P c
  refine ⟨V,sourceAccess V,V.source.width,V.source.short,?_,?_⟩
  · exact fun x hx => (V.source.same x).attained.mpr (P.yes _ hx)
  · intro x hx
    exact (V.source.same x).value.trans_le (hn _ hx)

/-- A sufficient interface if one wants the older, more restrictive
statement. Only the fields of a single fixed choice of tables are needed. -/
def StackTarget : Prop :=
  ∃ P : Parameters, ∀ c, PZK.CountAccess.Access (P.typed c).family

theorem stackTarget_iff :
    StackTarget ↔ ∃ P : Parameters, ∀ c, PZK.Uniform (P.typed c).family := by
  simp only [StackTarget,CountAccess.typed_uniform_iff]

theorem stack_short (h : StackTarget) : PZK.ShortTapeLower := by
  obtain ⟨P,m⟩ := stackTarget_iff.mp h
  obtain ⟨s,hp,hs,hn⟩ := P.gap
  refine ⟨s,hp,hs,fun L hL => ?_⟩
  rw [← languages] at hL
  obtain ⟨c,rfl⟩ := hL
  let G := P.typed c
  refine ⟨G.family,m c,G.width,G.short,?_,?_⟩
  · exact fun x hx => (G.same x).attained.mpr (P.yes _ hx)
  · intro x hx
    exact (G.same x).value.trans_le (hn _ hx)

theorem stack_only (h : StackTarget) : LIN91.Theorem9_1 ∧ PZK.Theorem10_1 := by
  have thm := PZK.theorem_10_1_of_short_tape (stack_short h)
  exact ⟨LIN91.theorem_9_1_of_10_1 thm,thm⟩

end Fast
