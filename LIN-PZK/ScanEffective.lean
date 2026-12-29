import ScanDigits
import ScanGame
import Effective
import Implementation

/-!
# Effective access to block games from a coherent row sampler

The bounded tape read is primitive recursive, even if the sampler's
output for an out-of-range index differs from that of its low bits.
No search for a row with the same identifier enters this evaluator.
-/

noncomputable section
namespace PZK.ScanGame
open LinearTest LinearTest.Canon LinearTest.Game Primrec

/-- A fixed, injective binary encoding of all finite output words. -/
abbrev encoded (s : Sampler) : LCS :=
  game s ScanDigits.encode (faithful _ _ ScanDigits.encode_injective)

theorem encoded_four (s : Sampler) : ArityFour (encoded s) :=
  four _ _ _

private theorem selection {X Y I : Type} [Primcodable X] [Primcodable Y] [Primcodable I]
    [Fintype I] (f : I → X → Y) (hf : ∀ i, Primrec (f i))
    {i : X → I} (hi : Primrec i) : Primrec (fun x => f (i x) x) := by
  let e := Fintype.equivFin I
  have h : Primrec₂ (fun k => f (e.symm k)) := fin_curry₁.mpr (fun _ => hf _)
  exact (h.comp ((dom_fintype e).comp hi) Primrec.id).of_eq (fun x => by simp)

variable {X : Type} [Primcodable X]

private abbrev Key := Fin 5 × Bool × Fin 256

private def root (S : X → Sampler) (p : X × ℕ) : Fin (encoded (S p.1)).rows :=
  (encoded (S p.1)).draw fun i => Flat.bits (p.2/256) i.val

private def source (S : X → Sampler) (p : X × ℕ) := (p.2/256) % 2^(S p.1).tape

private def key (S : X → Sampler) (p : X × ℕ) : Key :=
  (⟨(encoded (S p.1)).arity (root S p),Nat.lt_succ_of_le (encoded_four _ _)⟩,
    (encoded (S p.1)).rhs (root S p),⟨p.2%256,Nat.mod_lt _ (by decide)⟩)

variable {S : X → Sampler} (h : Effective S)
include h

private theorem source_pr : Primrec (source S) :=
  nat_mod.comp (nat_div.comp snd (const 256)) (Flat.powTwo_pr.comp (h.tape.comp fst))

private theorem root_pr : Primrec (fun p : X × ℕ => (root S p).val) := by
  apply (ScanDigits.encode_pr.comp (h.name.comp (fst.pair (source_pr h)))).of_eq
  intro p
  unfold root encoded source
  erw [draw,Canon.bits_val]

private theorem key_pr : Primrec (key S) := by
  have width : Primrec (fun p => (key S p).1) := by
    apply fin_val_iff.mp
    apply (h.arities.comp (fst.pair (source_pr h))).of_eq
    intro p
    change (S p.1).ar (source S p) = (encoded (S p.1)).arity (root S p)
    unfold root encoded source
    erw [arity,Canon.bits_val]
  have sign : Primrec (fun p => (key S p).2.1) := by
    apply (h.rhs.comp (fst.pair (source_pr h))).of_eq
    intro p
    change (S p.1).rhs (source S p) = (encoded (S p.1)).rhs (root S p)
    unfold root encoded source
    erw [rhs,Canon.bits_val]
  have slot : Primrec (fun p => (key S p).2.2) :=
    fin_val_iff.mp (nat_mod.comp snd (const 256))
  exact width.pair (sign.pair slot)

private theorem columns_pr (i : Fin 4) : Primrec (fun p : X × ℕ =>
    columns (encoded (S p.1)) (root S p) i) := by
  have access : Primrec (fun p : X × ℕ =>
      ScanDigits.encode ((S p.1).label (source S p) i.val)) :=
    ScanDigits.encode_pr.comp (h.label.comp (fst.pair ((source_pr h).pair (const i.val))))
  have ha := h.arities.comp (fst.pair (source_pr h))
  refine (Primrec.ite (nat_lt.comp (const i.val) ha) access (const 0)).of_eq ?_
  intro p
  unfold root encoded source
  erw [columns_eq,Canon.bits_val]

variable (T : PZK.Table)

private theorem record_name : Primrec (fun p : X × ℕ =>
    (readRow T (encoded (S p.1)) (encoded_four _) p.2).name) := by
  let pick (k : Key) := (T k.1 k.2.1 k.2.2).name
  exact selection (fun k (p : X × ℕ) => (pick k).eval (root S p).val
      (columns (encoded (S p.1)) (root S p)))
    (fun k => Expr.eval_pr (root_pr h) (columns_pr h) (pick k)) (key_pr h)

private theorem record_column (i : Fin 4) : Primrec (fun p : X × ℕ =>
    (readRow T (encoded (S p.1)) (encoded_four _) p.2).label i) := by
  let pick (k : Key) := (T k.1 k.2.1 k.2.2).label i
  exact selection (fun k (p : X × ℕ) => (pick k).eval (root S p).val
      (columns (encoded (S p.1)) (root S p)))
    (fun k => Expr.eval_pr (root_pr h) (columns_pr h) (pick k)) (key_pr h)

private theorem record_label : Primrec (fun p : X × ℕ × ℕ =>
    (readRow T (encoded (S p.1)) (encoded_four _) p.2.1).label
      ⟨p.2.2%4,Nat.mod_lt _ (by decide)⟩) := by
  let idx (p : X × ℕ × ℕ) : Fin 4 := ⟨p.2.2%4,Nat.mod_lt _ (by decide)⟩
  have hi : Primrec idx := fin_val_iff.mp (nat_mod.comp (snd.comp snd) (const 4))
  exact selection (fun i (p : X × ℕ × ℕ) =>
      (readRow T (encoded (S p.1)) (encoded_four _) p.2.1).label i)
    (fun i => (record_column h T i).comp (fst.pair (fst.comp snd))) hi

private theorem record_single : Primrec (fun p : X × ℕ =>
    (readRow T (encoded (S p.1)) (encoded_four _) p.2).single) :=
  (dom_fintype (fun k : Key => (T k.1 k.2.1 k.2.2).single)).comp (key_pr h)

private theorem record_rhs : Primrec (fun p : X × ℕ =>
    (readRow T (encoded (S p.1)) (encoded_four _) p.2).rhs) :=
  (dom_fintype (fun k : Key => (T k.1 k.2.1 k.2.2).rhs)).comp (key_pr h)

theorem compiled (F : X → Sampler)
    (hs : ∀ x, Compiled T (encoded (S x)) (encoded_four _) (F x)) : Effective F where
  tape := (nat_add.comp h.tape (const 8)).of_eq fun x => (hs x).tape.symm
  name := (list_cons.comp (record_name h T) (const [])).of_eq
    fun p => ((hs p.1).name p.2).symm
  label := (list_cons.comp (record_label h T) (const [])).of_eq
    fun p => ((hs p.1).label p.2.1 p.2.2).symm
  single := (record_single h T).of_eq fun p => ((hs p.1).single p.2).symm
  rhs := (record_rhs h T).of_eq fun p => ((hs p.1).rhs p.2).symm

theorem effective : Effective (fun x => descriptorSampler (encoded (S x))) :=
  compiled h plans _ (fun x => descriptor_compiled _ (encoded_four (S x)))

theorem renumbered : Canon.Renumbered (fun x =>
    Blocks.game (encoded (S x)) (encoded_four _)) := by
  refine ⟨_,(effective h).access,fun x => ?_⟩
  obtain ⟨e⟩ := descriptor_sameDraw (encoded (S x)) (encoded_four _)
  exact ⟨PUnit,PUnit,inferInstance,inferInstance,inferInstance,inferInstance,⟨e.symm⟩⟩

end PZK.ScanGame
