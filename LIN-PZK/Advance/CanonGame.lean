import Advance.CanonBase

/-! Canonical indexing by bounded search, used for decidable access.
Only rows in the sampler support matter, but all indices, including
unreachable ones, satisfy the structural requirements of an LCS. -/
noncomputable section
namespace LinearTest.Canon

def rep (f : ℕ → List ℕ) (n j : ℕ) :=
  Nat.findGreatest (fun k => f k = f j) (n - 1)

theorem rep_lt (f : ℕ → List ℕ) {n j : ℕ} (h : j < n) : rep f n j < n := by
  have h' : rep f n j ≤ n - 1 := Nat.findGreatest_le _
  omega

theorem rep_spec (f : ℕ → List ℕ) {n j : ℕ} (h : j < n) : f (rep f n j) = f j :=
  Nat.findGreatest_spec (P := fun k => f k = f j) (show j ≤ n - 1 by omega) rfl

theorem rep_eq (f : ℕ → List ℕ) {n i j : ℕ} (hi : i < n) (hj : j < n) :
    rep f n i = rep f n j ↔ f i = f j := by
  constructor
  · intro h
    exact (rep_spec f hi).symm.trans ((congrArg f h).trans (rep_spec f hj))
  · intro h
    unfold rep
    rw [h]

namespace Sampler
variable (S : Sampler)

def pairs (k : ℕ) := S.label (k / 4) (k % 4)

theorem pairs_at (j a : ℕ) (ha : a < 4) : S.pairs (4*j+a) = S.label j a := by
  unfold pairs
  rw [show (4*j+a)/4 = j by omega,show (4*j+a)%4 = a by omega]

def columnID (j a : ℕ) := rep S.pairs (4*2^S.tape) (4*j+a)

theorem columnID_eq {j k a b : ℕ} (hj : j < 2^S.tape) (hk : k < 2^S.tape)
    (ha : a < 4) (hb : b < 4) :
    S.columnID j a = S.columnID k b ↔ S.label j a = S.label k b := by
  unfold columnID
  rw [rep_eq _ (by omega) (by omega), S.pairs_at j a ha, S.pairs_at k b hb]

def ar (j : ℕ) : ℕ := if S.single j then 1 else 4

theorem ar_le (j : ℕ) : S.ar j ≤ 4 := by unfold ar; split <;> decide

def draw (t : Fin S.tape → Bool) : Fin (2^S.tape) :=
  ⟨rep S.name (2^S.tape) (Flat.bitsEquiv _ t).val,rep_lt _ (Flat.bitsEquiv _ t).isLt⟩

def col (r : Fin (2^S.tape)) (i : Fin (S.ar r.val)) : Fin (4*2^S.tape) :=
  ⟨S.columnID r.val i.val,rep_lt S.pairs (j:=4*r.val+i.val) (n:=4*2^S.tape) (by
    have := i.isLt.trans_le (S.ar_le r.val)
    have := r.isLt
    omega)⟩

theorem col_eq (r s : Fin (2^S.tape)) (i : Fin (S.ar r.val)) (j : Fin (S.ar s.val)) :
    S.col r i = S.col s j ↔ S.label r.val i.val = S.label s.val j.val :=
  Fin.ext_iff.trans (S.columnID_eq r.isLt s.isLt
    (i.isLt.trans_le (S.ar_le r.val)) (j.isLt.trans_le (S.ar_le s.val)))

theorem col_distinct (r : Fin (2^S.tape)) : Function.Injective (S.col r) := by
  intro i j h
  apply Fin.ext
  have hi := i.isLt
  have hj := j.isLt
  cases hs : S.single r.val with
  | false =>
    exact S.distinct _ r.isLt hs _ _ (i.isLt.trans_le (S.ar_le _))
      (j.isLt.trans_le (S.ar_le _)) ((S.col_eq r r i j).mp h)
  | true =>
    have : S.ar r.val = 1 := by simp [ar,hs]
    omega

def game : Game.LCS where
  tape := S.tape
  rows := 2^S.tape
  vars := 4*2^S.tape
  draw := S.draw
  arity r := S.ar r.val
  positive r := by unfold ar; split <;> decide
  maxArity := 4
  width r := S.ar_le r.val
  port := S.col
  distinct := S.col_distinct
  rhs r := S.rhs r.val

theorem four : Game.ArityFour S.game := fun r => S.ar_le r.val

theorem draw_eq (t u : Fin S.tape → Bool) :
    S.game.draw t = S.game.draw u ↔
      S.name (Flat.bitsEquiv _ t).val = S.name (Flat.bitsEquiv _ u).val :=
  Fin.ext_iff.trans (rep_eq S.name (Flat.bitsEquiv _ t).isLt (Flat.bitsEquiv _ u).isLt)

theorem draw_data (t : Fin S.tape → Bool) :
    S.single (S.draw t).val = S.single (Flat.bitsEquiv _ t).val ∧
    S.rhs (S.draw t).val = S.rhs (Flat.bitsEquiv _ t).val ∧
    ∀ a, a < 4 → S.label (S.draw t).val a = S.label (Flat.bitsEquiv _ t).val a :=
  S.coherent _ _ (S.draw t).isLt (Flat.bitsEquiv _ t).isLt
    (rep_spec S.name (Flat.bitsEquiv _ t).isLt)

theorem draw_arity (t : Fin S.tape → Bool) :
    S.game.arity (S.game.draw t) = if S.single (Flat.bitsEquiv _ t).val then 1 else 4 := by
  change (if S.single (S.draw t).val then 1 else 4 : ℕ) = _
  rw [(S.draw_data t).1]

theorem draw_rhs (t : Fin S.tape → Bool) :
    S.game.rhs (S.game.draw t) = S.rhs (Flat.bitsEquiv _ t).val :=
  (S.draw_data t).2.1

theorem port_eq (t u : Fin S.tape → Bool)
    (i : Fin (S.game.arity (S.game.draw t))) (j : Fin (S.game.arity (S.game.draw u))) :
    S.game.port (S.game.draw t) i = S.game.port (S.game.draw u) j ↔
      S.label (Flat.bitsEquiv _ t).val i.val = S.label (Flat.bitsEquiv _ u).val j.val := by
  refine (S.col_eq (S.draw t) (S.draw u) i j).trans ?_
  rw [(S.draw_data t).2.2 _ (i.isLt.trans_le (S.four _)),
      (S.draw_data u).2.2 _ (j.isLt.trans_le (S.four _))]

end Sampler
end LinearTest.Canon
