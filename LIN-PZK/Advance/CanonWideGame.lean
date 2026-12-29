import Advance.CanonWideBase
import Advance.CanonGeneral

/-! Canonical indexing with a variable number of ports per row.
Every random tape indexes a legal row. Exactly one representative
of each name lies in the support of the canonical draw. -/
noncomputable section
namespace LinearTest.Canon.General
namespace Sampler
variable (S : Sampler)

def pairs (k : ℕ) := S.label (k / S.width) (k % S.width)

theorem pairs_at (j a : ℕ) (ha : a < S.width) :
    S.pairs (S.width*j+a) = S.label j a := by
  unfold pairs
  rw [Nat.add_comm, Nat.add_mul_div_left _ _ (Nat.zero_le a |>.trans_lt ha),
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, Nat.div_eq_of_lt ha, Nat.zero_add]

def columnID (j a : ℕ) :=
  rep S.pairs (S.width*2^S.tape) (S.width*j+a)

theorem index_lt {j a : ℕ} (hj : j < 2^S.tape) (ha : a < S.arity j) :
    S.width*j+a < S.width*2^S.tape := by
  have h := ha.trans_le (S.bounded j hj).2
  calc
    _ < S.width*j+S.width := Nat.add_lt_add_left h _
    _ = S.width*(j+1) := (Nat.mul_succ _ _).symm
    _ ≤ _ := Nat.mul_le_mul_left _ hj

theorem columnID_eq {j k a b : ℕ} (hj : j < 2^S.tape) (hk : k < 2^S.tape)
    (ha : a < S.arity j) (hb : b < S.arity k) :
    S.columnID j a = S.columnID k b ↔ S.label j a = S.label k b := by
  unfold columnID
  rw [rep_eq _ (S.index_lt hj ha) (S.index_lt hk hb),
    S.pairs_at j a (ha.trans_le (S.bounded _ hj).2),
    S.pairs_at k b (hb.trans_le (S.bounded _ hk).2)]

def draw (t : Fin S.tape → Bool) : Fin (2^S.tape) :=
  ⟨rep S.name (2^S.tape) (Flat.bitsEquiv _ t).val,rep_lt _ (Flat.bitsEquiv _ t).isLt⟩

def col (r : Fin (2^S.tape)) (i : Fin (S.arity r.val)) : Fin (S.width*2^S.tape) :=
  ⟨S.columnID r.val i.val,rep_lt S.pairs (S.index_lt r.isLt i.isLt)⟩

theorem col_eq (r s : Fin (2^S.tape)) (i : Fin (S.arity r.val)) (j : Fin (S.arity s.val)) :
    S.col r i = S.col s j ↔ S.label r.val i.val = S.label s.val j.val :=
  Fin.ext_iff.trans (S.columnID_eq r.isLt s.isLt i.isLt j.isLt)

theorem col_distinct (r : Fin (2^S.tape)) : Function.Injective (S.col r) :=
  fun i j h => Fin.ext
    (S.distinct _ r.isLt _ _ i.isLt j.isLt ((S.col_eq r r i j).mp h))

def game : Game.LCS where
  tape := S.tape
  rows := 2^S.tape
  vars := S.width*2^S.tape
  draw := S.draw
  arity r := S.arity r.val
  positive r := (S.bounded _ r.isLt).1
  maxArity := S.width
  width r := (S.bounded _ r.isLt).2
  port := S.col
  distinct := S.col_distinct
  rhs r := S.rhs r.val

theorem draw_eq (t u : Fin S.tape → Bool) :
    S.game.draw t = S.game.draw u ↔
      S.name (Flat.bitsEquiv _ t).val = S.name (Flat.bitsEquiv _ u).val :=
  Fin.ext_iff.trans (rep_eq S.name (Flat.bitsEquiv _ t).isLt (Flat.bitsEquiv _ u).isLt)

theorem draw_data (t : Fin S.tape → Bool) :
    S.arity (S.draw t).val = S.arity (Flat.bitsEquiv _ t).val ∧
    S.rhs (S.draw t).val = S.rhs (Flat.bitsEquiv _ t).val ∧
    ∀ a, a < S.arity (S.draw t).val → S.label (S.draw t).val a =
      S.label (Flat.bitsEquiv _ t).val a :=
  S.coherent _ _ (S.draw t).isLt (Flat.bitsEquiv _ t).isLt
    (rep_spec S.name (Flat.bitsEquiv _ t).isLt)

theorem draw_arity (t : Fin S.tape → Bool) :
    S.game.arity (S.game.draw t) = S.arity (Flat.bitsEquiv _ t).val :=
  (S.draw_data t).1

theorem draw_rhs (t : Fin S.tape → Bool) :
    S.game.rhs (S.game.draw t) = S.rhs (Flat.bitsEquiv _ t).val :=
  (S.draw_data t).2.1

theorem port_eq (t u : Fin S.tape → Bool)
    (i : Fin (S.game.arity (S.game.draw t))) (j : Fin (S.game.arity (S.game.draw u))) :
    S.game.port (S.game.draw t) i = S.game.port (S.game.draw u) j ↔
      S.label (Flat.bitsEquiv _ t).val i.val = S.label (Flat.bitsEquiv _ u).val j.val := by
  refine (S.col_eq (S.draw t) (S.draw u) i j).trans ?_
  rw [(S.draw_data t).2.2 _ i.isLt,(S.draw_data u).2.2 _ j.isLt]

end Sampler

def Models.sameDraw {S : Sampler} {G : Game.LCS} (h : Models S G) :
    Game.SameDraw S.game G h.J h.K where
  e := h.e
  «alias» t u := (S.draw_eq _ _).trans (h.row t u)
  arity t := (S.draw_arity _).trans (h.arity t)
  rhs t := (S.draw_rhs _).trans (h.rhs t)
  port t u i j := (S.port_eq _ _ i j).trans
    (h.port t u (Fin.cast ((S.draw_arity _).trans (h.arity t)) i)
      (Fin.cast ((S.draw_arity _).trans (h.arity u)) j))

end LinearTest.Canon.General
