import Advance.CanonGame
import Advance.AliasDraw
import Local

/-!
# Direct numeric names for a coherent sampler

A row identifier and the identifiers of its incident variables can be read
from a single tape. The finite LCS description gives values even to unused
rows, while comparisons on all sampled questions agree with the canonical
game. The scan identity below evaluates the block transformation directly
on sampler outputs.
-/
noncomputable section
namespace PZK.ScanGame
open LinearTest Game Canon Flat Finset

variable (S : Sampler) (f : List ℕ → ℕ)

/-- Only within-alphabet comparisons on the tape support matter. -/
structure Faithful : Prop where
  name : ∀ j k, j < 2^S.tape → k < 2^S.tape →
    f (S.name j) = f (S.name k) → S.name j = S.name k
  label : ∀ j k a b, j < 2^S.tape → k < 2^S.tape → a < 4 → b < 4 →
    f (S.label j a) = f (S.label k b) → S.label j a = S.label k b

theorem faithful (h : Function.Injective f) : Faithful S f :=
  ⟨fun _ _ _ _ e => h e,fun _ _ _ _ _ _ _ _ e => h e⟩

private abbrev Index := Fin (2^S.tape)

private def rowCode (j : Index S) := f (S.name j.val)
private def columnCode (p : Index S × Fin 4) := f (S.label p.1.val p.2.val)

private def bound {α : Type} [Fintype α] (g : α → ℕ) := (univ.sup g) + 1
private def number {α : Type} [Fintype α] (g : α → ℕ) (a : α) : Fin (bound g) :=
  ⟨g a,Nat.lt_succ_of_le (le_sup (f := g) (mem_univ a))⟩

/-- Used to give semantics to the row alphabet. This choice will be
eliminated from the evaluation of all sampled rows. -/
private def index (r : ℕ) : Index S := Function.invFun (rowCode S f) r

private theorem code_index (j : Index S) :
    rowCode S f (index S f (rowCode S f j)) = rowCode S f j :=
  Function.invFun_eq ⟨j,rfl⟩

private def size (r : ℕ) :=
  if rowCode S f (index S f r) = r then S.ar (index S f r).val else 1

private theorem size_le (r : ℕ) : size S f r ≤ S.ar (index S f r).val := by
  unfold size
  split
  · exact le_rfl
  · unfold Sampler.ar
    split <;> decide

private theorem width (r : ℕ) : size S f r ≤ 4 :=
  (size_le S f r).trans (S.ar_le _)

private def column (r : ℕ) (i : Fin (size S f r)) : Fin (bound (columnCode S f)) :=
  number (columnCode S f) (index S f r,⟨i.val,i.isLt.trans_le (width S f _)⟩)

variable (hf : Faithful S f)

include hf in
private theorem distinct (r : ℕ) : Function.Injective (column S f r) := by
  intro i k h
  apply Fin.ext
  let j := index S f r
  have hi := i.isLt.trans_le (size_le S f r)
  have hk := k.isLt.trans_le (size_le S f r)
  have hi4 := hi.trans_le (S.ar_le _)
  have hk4 := hk.trans_le (S.ar_le _)
  have he := hf.label j.val j.val i.val k.val j.isLt j.isLt hi4 hk4 (congrArg Fin.val h)
  cases hs : S.single j.val with
  | false => exact S.distinct _ j.isLt hs _ _ hi4 hk4 he
  | true =>
    have h1 : S.ar (index S f r).val = 1 := by
      change S.ar j.val = 1
      simp [Sampler.ar,hs]
    omega

def game : LCS where
  tape := S.tape
  rows := bound (rowCode S f)
  vars := bound (columnCode S f)
  draw t := number (rowCode S f) (bitsEquiv _ t)
  arity r := size S f r.val
  positive r := by
    unfold size Sampler.ar
    split_ifs <;> decide
  maxArity := 4
  width r := width S f r.val
  port r := column S f r.val
  distinct r := distinct S f hf r.val
  rhs r := S.rhs (index S f r.val).val

theorem tape : (game S f hf).tape = S.tape := rfl

theorem four : ArityFour (game S f hf) := fun r => width S f r.val

theorem draw (t : Fin S.tape → Bool) :
    ((game S f hf).draw t).val = f (S.name (bitsEquiv _ t).val) := rfl

include hf in
private theorem data (j : Index S) :
    S.single (index S f (rowCode S f j)).val = S.single j.val ∧
    S.rhs (index S f (rowCode S f j)).val = S.rhs j.val ∧
    ∀ i, i < 4 → S.label (index S f (rowCode S f j)).val i = S.label j.val i :=
  S.coherent _ _ (index S f _).isLt j.isLt
    (hf.name _ _ (index S f _).isLt j.isLt (code_index S f j))

theorem arity (t : Fin S.tape → Bool) :
    (game S f hf).arity ((game S f hf).draw t) = S.ar (bitsEquiv _ t).val := by
  change size S f (rowCode S f (bitsEquiv _ t)) = _
  rw [size,if_pos (code_index _ _ _),Sampler.ar,Sampler.ar,(data S f hf _).1]

theorem rhs (t : Fin S.tape → Bool) :
    (game S f hf).rhs ((game S f hf).draw t) = S.rhs (bitsEquiv _ t).val :=
  (data S f hf _).2.1

theorem port (t : Fin S.tape → Bool)
    (i : Fin ((game S f hf).arity ((game S f hf).draw t))) :
    ((game S f hf).port ((game S f hf).draw t) i).val =
      f (S.label (bitsEquiv _ t).val i.val) :=
  congrArg f ((data S f hf _).2.2 _ (i.isLt.trans_le (four S f hf _)))

def sameDraw : SameDraw (game S f hf) S.game PUnit PUnit where
  e := Equiv.refl _
  «alias» t u := by
    rw [S.draw_eq,Fin.ext_iff,draw,draw]
    exact ⟨hf.name _ _ (bitsEquiv _ t.1).isLt (bitsEquiv _ u.1).isLt,congrArg f⟩
  arity t := (arity S f hf t.1).trans (S.draw_arity t.1).symm
  rhs t := (rhs S f hf t.1).trans (S.draw_rhs t.1).symm
  port t u i k := by
    rw [S.port_eq,Fin.ext_iff,port,port]
    exact ⟨hf.label _ _ _ _ (bitsEquiv _ t.1).isLt (bitsEquiv _ u.1).isLt
      (i.isLt.trans_le (four S f hf _)) (k.isLt.trans_le (four S f hf _)),congrArg f⟩

/-- Direct sampler expression, with zero padding of unused ports. -/
def sample (T : PZK.Table) (j : ℕ) : Record :=
  (T ⟨S.ar (j/256),Nat.lt_succ_of_le (S.ar_le _)⟩ (S.rhs (j/256))
    ⟨j%256,Nat.mod_lt _ (by decide)⟩).run (f (S.name (j/256)))
      (fun i => if i.val < S.ar (j/256) then f (S.label (j/256) i.val) else 0)

theorem columns_eq (t : Fin S.tape → Bool) :
    columns (game S f hf) ((game S f hf).draw t) =
      fun i => if i.val < S.ar (bitsEquiv _ t).val
        then f (S.label (bitsEquiv _ t).val i.val) else 0 := by
  funext i
  unfold columns
  split
  · rename_i hi
    rw [port, if_pos (hi.trans_eq (arity S f hf _))]
  · rename_i hi
    rw [if_neg (by rw [← arity S f hf t]; exact hi)]

theorem readRow_eq (T : PZK.Table) (j : ℕ) (hj : j < 2^(S.tape+8)) :
    readRow T (game S f hf) (four S f hf) j = sample S f T j := by
  have hk : j / 256 < 2^S.tape := by
    rw [pow_add,show (2:ℕ)^8 = 256 by decide] at hj
    omega
  let t : Fin S.tape → Bool := fun i => bits (j/256) i.val
  have ht : (bitsEquiv S.tape t).val = j/256 :=
    congrArg Fin.val ((bitsEquiv S.tape).apply_symm_apply ⟨_,hk⟩)
  have ha : (⟨(game S f hf).arity ((game S f hf).draw t),
      Nat.lt_succ_of_le (four S f hf _)⟩ : Fin 5) =
      ⟨S.ar (j/256),Nat.lt_succ_of_le (S.ar_le _)⟩ :=
    Fin.ext ((arity S f hf t).trans (congrArg S.ar ht))
  unfold readRow sample
  dsimp only
  erw [ha,rhs S f hf t,draw S f hf t,columns_eq S f hf t,ht]

end PZK.ScanGame
