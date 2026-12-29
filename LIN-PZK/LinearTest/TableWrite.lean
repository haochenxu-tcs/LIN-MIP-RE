import LinearTest.TableLaw
import LinearTest.RunPerfect
import LinearTest.DrawModel

/-! # Encoding honest arithmetic data and reading at every external origin -/
noncomputable section
namespace LinearTest.Table8
open ChartsRecovery Chart Finset
open scoped Classical BigOperators
open Arithmetic

variable {k M L m : ℕ} {H : PolyGate.Poly k} [NeZero M]
    (D : Run.Tables H L M)

def ordinary : Plain H → ZMod L → Bundle M
  | .inl (.inl i), _ => encodeReg (D.P i)
  | .inl (.inr j), _ => encodeReg {D.P .unit with B := D.Q j}
  | .inr false, x => extFile D.ext x
  | .inr true, _ => twistFile D.ext

def insert (i : PolyGate.Wire H) : InnerFile M :=
  innerEncode (encodeReg (D.P (.old i))) (encodeReg (D.P .scale)) (D.inner i)

def storeAll : Book H L M
  | .inl (i,b), x => ordinary D i x b
  | .inr (i,j,b), _ => packSection (baseKind j) (insert D i j) b

def rebase (g : Book H L M) (s : ZMod L) : Book H L M := fun j x => g j (s+x)

theorem row_store (s : ZMod L) (i : PolyGate.Wire H) :
    row H (rebase (storeAll D) s) i = insert D i := by
  funext j
  exact unpack_pack (baseKind j) (insert D i j)

theorem read_store (s : ZMod L) : tables H (rebase (storeAll D) s) =
    { D with ext := D.ext.atBase s } := by
  have h2 : extTable (main H (rebase (storeAll D) s) (.inr false))
      (main H (rebase (storeAll D) s) (.inr true) 0) = D.ext.atBase s :=
    extTable_encode (D.ext.atBase s)
  unfold tables
  rw [h2]
  have hh (i) : nest (register H (rebase (storeAll D) s) (.old i))
      (register H (rebase (storeAll D) s) .scale) (row H (rebase (storeAll D) s) i) = D.inner i := by
    rw [row_store]
    rfl
  simp_rw [hh]
  rfl

theorem base_read [NeZero L] (s : ZMod L) (E : ZMod L) (p : Run.Pair L) (z : Fin 8 → ZMod M) :
    decideAt H E p (visible H (rebase (storeAll D) s) E p z) =
    Run.acceptAt D E.val s (combined L M (p,z)) := by
  rw [visible_eq,read_store]
  have hz : (D.ext.atBase s).atBase 0 = D.ext.atBase s := by simp [Run.External.atBase]
  simp only [Run.acceptAt,Run.outside,hz]

variable (H : PolyGate.Poly k) (hm : 0 < m) (E : Draw.Residue m)

def paintBook (g : Book H (2^m) M) : (plan H hm E).HonestTable layout M :=
  fun j a x => enc (g j.1 a x) j.2

omit [NeZero M] in
theorem paint_read (g : Book H (2^m) M) (a : Draw.Parameters m 0)
    (s : Draw.Residue m) (z : Fin 8 → ZMod M) :
    (plan H hm E).accept a ((plan H hm E).tuple layout M (paintBook H hm E g) a s z) =
    decideAt H E (addressPair a) (visible H (rebase g s) E (addressPair a) z) := by
  let f := encodeProgram layout (view H) move hm E (decideAt H E) (rebase g s)
  have h := window_observe layout (view H) move hm E (decideAt H E) f a z
  dsimp only [f] at h
  rw [decode_encode_program] at h
  exact congrArg (decideAt H E (addressPair a)) h

end LinearTest.Table8
