import LinearTest.TableBridge
import LinearTest.DrawWin

/-! # RE predicates and fixed-arity bit reads at translated split charts

This is an arithmetic assertion about the target query law of a plan.
No quantum strategy or representation hypothesis occurs in the statement. -/
noncomputable section
namespace LinearTest.Table8
open ChartsRecovery Chart Finset
open scoped Classical BigOperators
open Reduction

variable {k m : ℕ} (H : PolyGate.Poly k) (hm : 0 < m) (E : Draw.Residue m)

theorem joint_zero {n : ℕ} (P : Draw.Plan 8 n Style)
    (hc : ∀ j a, P.ty (j,a) = P.ty (j,0)) {M : ℕ} [NeZero M]
    (f : P.HonestTable layout M) (hf : P.Exact layout M f) :
    ∃ g : Tape.Tables layout P.target M, joint layout P.target M g = 0 := by
  let a (j : P.J) (t : Draw.Residue P.m) : (Fin (layout (P.ty (j,t))).width → ZMod M) → Bool :=
    (hc j t).symm ▸ f j t
  have ha (j : P.J) (t : Draw.Residue P.m) (z : Fin 8 → ZMod M) :
      a j t (reduced M (layout (P.ty (j,t))).v z) =
      f j t (reduced M (layout (P.ty (j,0))).v z) := by
    unfold a
    exact (show ∀ (V : Style) (e : V = P.ty (j,0)),
      (e.symm ▸ f j t : (Fin (layout V).width → ZMod M) → Bool) (reduced M (layout V).v z) =
      f j t (reduced M (layout (P.ty (j,0))).v z) from
        fun V e => by subst V; rfl) _ (hc j t)
  refine ⟨fun j => a j.1 j.2,?_⟩
  apply le_antisymm _ (joint_nn ..)
  unfold joint torusLoss
  haveI : Nonempty P.target.Ω := inferInstanceAs (Nonempty (Draw.Parameters P.m P.t))
  apply expect_le univ_nonempty
  intro u _
  rw [rate_expect]
  apply expect_le univ_nonempty
  intro z _
  dsimp only [Draw.Plan.target]
  simp only [ha]
  have he : P.accept u (P.tuple layout M f u 0 z) = true := hf u 0 z
  unfold Draw.Plan.tuple at he
  simp only [zero_add] at he
  split
  · exact le_rfl
  · rename_i h; exact False.elim (h he)

theorem disjoint (hy : Yes H (plan H hm E)) (hn : No H (plan H hm E)) : False := by
  obtain ⟨M,hM,_,_,f,he⟩ := hy 1 one_pos
  obtain ⟨g,hg⟩ := joint_zero _ (fun _ _ => rfl) f he
  exact not_lt.mpr (by norm_num : (0:ℝ) ≤ 1/10^22) ((hn M g).trans_eq hg)

theorem bit_dichotomy (A : Prop) (hy : A → Run.Perfect H E.val (2^m))
    (hn : ¬A → Run.Rejects H E.val (2^m)) :
    (A ↔ Yes H (plan H hm E)) ∧ (¬A ↔ No H (plan H hm E)) := by
  have ha := fun h => yes H hm E (hy h)
  have hb := fun h => no H hm E (hn h)
  exact ⟨⟨ha,fun h => by_contra fun g => disjoint H hm E h (hb g)⟩,
    ⟨hb,fun h g => disjoint H hm E (ha g) h⟩⟩

theorem halting_bits :
    ∃ k, ∃ H : PolyGate.Poly k, ∀ (m : ℕ) (hm : 0 < m) (E : Draw.Residue m),
      (((Reduction.decodeProgram E.val).eval 0).Dom ↔ Yes H (plan H hm E)) ∧
      ((¬((Reduction.decodeProgram E.val).eval 0).Dom) ↔ No H (plan H hm E)) := by
  obtain ⟨k,H,h⟩ := Run.halting
  refine ⟨k,H,fun m hm E => ?_⟩
  obtain ⟨h1,h2⟩ := h E.val (2^m) (one_lt_pow₀ (by norm_num) hm.ne') E.val_lt
  exact bit_dichotomy H hm E _ h1.mp h2.mp

def instancePlan (E : ℕ) : Draw.Plan 8 (arity H) Style :=
  plan H (m := E.log2 + 1) (Nat.succ_pos _) (E : ZMod (2^(E.log2+1)))

theorem re_bits :
    ∃ k, ∃ H : PolyGate.Poly k, ∀ A : List Bool → Prop, REPred A →
    ∃ (e B : List Bool → ℕ) (K : ℕ), Primrec e ∧ Primrec B ∧
      (∀ x, 0 < e x ∧ B x = 2 ^ ((e x).log2 + 1) ∧ 1 < B x ∧ e x < B x ∧
        (B x).log2 ≤ K + 60 * x.length) ∧
      ∀ x, (A x ↔ Yes H (instancePlan H (e x))) ∧
        (¬A x ↔ No H (instancePlan H (e x))) := by
  obtain ⟨k,H,hH⟩ := halting_bits
  refine ⟨k,H,fun A hA => ?_⟩
  obtain ⟨e,B,K,he,hB,hb,hA'⟩ := input_numbers hA
  have hb' (x : List Bool) := (hb x).2.2.2
  refine ⟨e,B,K,he,hB,fun x => ⟨(hb x).1,(hb x).2.1,(hb' x).1,(hb' x).2.1,
    (hb' x).2.2.2.2.1⟩,fun x => ?_⟩
  have hl : e x < 2^((e x).log2+1) := (hb' x).2.1.trans_eq (hb x).2.1
  have hi := hH _ (Nat.succ_pos (e x).log2) (e x)
  rw [ZMod.val_natCast,Nat.mod_eq_of_lt hl] at hi
  have hx := (hA' x 0).symm.trans (endpoint_zero _)
  exact ⟨hx.trans hi.1,(not_congr hx).trans hi.2⟩

end LinearTest.Table8
