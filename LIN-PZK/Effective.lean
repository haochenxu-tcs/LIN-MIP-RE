import LocalSpec
import Uniform

/-!
# Effective access to the locally transformed sampler

A fixed, finite choice of expression trees gives the row and column
identifiers. The primitive recursion proof acts on all numerical arguments,
including port indices outside a row. A nonexistent port is read as zero.
-/

namespace PZK
open LinearTest LinearTest.Game Primrec

section
variable {X Y I : Type} [Primcodable X] [Primcodable Y] [Primcodable I] [Fintype I]

/-- Selecting one of finitely many primitive recursive functions. -/
private theorem selection (f : I → X → Y) (hf : ∀ i, Primrec (f i))
    {i : X → I} (hi : Primrec i) : Primrec (fun x => f (i x) x) := by
  let e := Fintype.equivFin I
  have h : Primrec₂ (fun k => f (e.symm k)) := fin_curry₁.mpr (fun _ => hf _)
  exact (h.comp ((dom_fintype e).comp hi) Primrec.id).of_eq (fun x => by simp)

theorem Expr.eval_pr {r : X → ℕ} {c : X → Fin 4 → ℕ} (hr : Primrec r)
    (hc : ∀ i, Primrec (fun x => c x i)) (e : Expr) :
    Primrec (fun x => e.eval (r x) (c x)) := by
  induction e with
  | lit n => exact const n
  | row => exact hr
  | col i => exact hc i
  | pair _ _ ha hb => exact Primrec₂.natPair.comp ha hb
  | low _ _ ha hb => exact nat_min.comp ha hb
  | high _ _ ha hb => exact nat_max.comp ha hb

end

namespace Uniform
variable {F : Family} (u : Uniform F)

private abbrev Arg := Word × ℕ
private abbrev Key := Fin 5 × Bool × Fin 256

private def root (F : Family) (p : Arg) : Fin (F p.1).rows :=
  (F p.1).draw fun i => Flat.bits (p.2/256) i.val

private def key (F : Family) (h : ∀ x, ArityFour (F x)) (p : Arg) : Key :=
  (⟨(F p.1).arity (root F p), Nat.lt_succ_of_le (h p.1 _)⟩,
   (F p.1).rhs (root F p), ⟨p.2%256, Nat.mod_lt _ (by decide)⟩)

include u

private theorem root_pr : Primrec (fun p : Arg => (root F p).val) :=
  u.draw_pr.comp (fst.pair (nat_div.comp snd (const 256)))

private theorem width_pr : Primrec (fun p : Arg => (F p.1).arity (root F p)) := by
  obtain ⟨_,ha,he⟩ := u.arity_pr
  exact (ha.comp (fst.pair u.root_pr)).of_eq fun _ => he _ _

private theorem key_pr (h : ∀ x, ArityFour (F x)) : Primrec (key F h) := by
  have width : Primrec (fun p => (key F h p).1) := fin_val_iff.mp u.width_pr
  have sign : Primrec (fun p => (key F h p).2.1) := by
    obtain ⟨_,hr,he⟩ := u.rhs_pr
    exact (hr.comp (fst.pair u.root_pr)).of_eq fun _ => he _ _
  have slot : Primrec (fun p => (key F h p).2.2) :=
    fin_val_iff.mp (nat_mod.comp snd (const 256))
  exact width.pair (sign.pair slot)

private theorem columns_pr (i : Fin 4) :
    Primrec (fun p : Arg => columns (F p.1) (root F p) i) := by
  obtain ⟨_,hp,he⟩ := u.port_pr
  have access := hp.comp (fst.pair (u.root_pr.pair (const i.val)))
  refine (Primrec.ite (nat_lt.comp (const i.val) u.width_pr)
    access (const 0)).of_eq ?_
  intro p
  unfold columns
  by_cases h : i.val < (F p.1).arity (root F p)
  · rw [if_pos h, dif_pos h]
    exact he _ _ ⟨_,h⟩
  · rw [if_neg h, dif_neg h]

variable (h : ∀ x, ArityFour (F x)) (T : Table)

private theorem output_pr : Primrec (fun p : Arg =>
    (readRow T (F p.1) (h p.1) p.2).name) := by
  let pick (k : Key) := (T k.1 k.2.1 k.2.2).name
  exact selection (fun k (p : Arg) => (pick k).eval (root F p).val
      (columns (F p.1) (root F p)))
    (fun k => Expr.eval_pr u.root_pr u.columns_pr (pick k)) (u.key_pr h)

private theorem localLabel_pr (i : Fin 4) : Primrec (fun p : Arg =>
    (readRow T (F p.1) (h p.1) p.2).label i) := by
  let pick (k : Key) := (T k.1 k.2.1 k.2.2).label i
  exact selection (fun k (p : Arg) => (pick k).eval (root F p).val
      (columns (F p.1) (root F p)))
    (fun k => Expr.eval_pr u.root_pr u.columns_pr (pick k)) (u.key_pr h)

private theorem label_pr : Primrec (fun p : Word × ℕ × ℕ =>
    (readRow T (F p.1) (h p.1) p.2.1).label ⟨p.2.2%4,Nat.mod_lt _ (by decide)⟩) := by
  let idx (p : Word × ℕ × ℕ) : Fin 4 := ⟨p.2.2%4,Nat.mod_lt _ (by decide)⟩
  have hi : Primrec idx := fin_val_iff.mp (nat_mod.comp (snd.comp snd) (const 4))
  exact selection (fun i (p : Word × ℕ × ℕ) =>
      (readRow T (F p.1) (h p.1) p.2.1).label i)
    (fun i => (u.localLabel_pr h T i).comp (fst.pair (fst.comp snd))) hi

private theorem single_pr : Primrec (fun p : Arg =>
    (readRow T (F p.1) (h p.1) p.2).single) :=
  (dom_fintype (fun k : Key => (T k.1 k.2.1 k.2.2).single)).comp (u.key_pr h)

private theorem localRhs_pr : Primrec (fun p : Arg =>
    (readRow T (F p.1) (h p.1) p.2).rhs) :=
  (dom_fintype (fun k : Key => (T k.1 k.2.1 k.2.2).rhs)).comp (u.key_pr h)

end Uniform

theorem compiled_effective {F : Family} (u : Uniform F)
    (h : ∀ x, ArityFour (F x)) (T : Table) (S : Word → Canon.Sampler)
    (hs : ∀ x, Compiled T (F x) (h x) (S x)) : Canon.Effective S where
  tape := (nat_add.comp u.tape_pr (const 8)).of_eq fun x => (hs x).tape.symm
  name := (list_cons.comp (u.output_pr h T) (const [])).of_eq
    fun p => ((hs p.1).name p.2).symm
  label := (list_cons.comp (u.label_pr h T) (const [])).of_eq
    fun p => ((hs p.1).label p.2.1 p.2.2).symm
  single := (u.single_pr h T).of_eq fun p => ((hs p.1).single p.2).symm
  rhs := (u.localRhs_pr h T).of_eq fun p => ((hs p.1).rhs p.2).symm

end PZK
