import Advance.ClockRows
import Mathlib.Data.List.OfFn

/-! An oracle with one input word and one full random tape. The fixed
alphabet encodings do not depend on the word length. The answer retains
the row identifier, its arity flag and sign, and all four column names. -/
noncomputable section
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 350000
namespace LinearTest.Time.Clock
open Parity Names Encode
open scoped Classical

variable {m t k b L p : ℕ} {A T V I : Type}

abbrev SnapshotCode := List ℕ × Bool × Bool × (Fin 4 → List ℕ)

def symCode [Fintype A] (a : A) : ℕ := (Fintype.equivFin A a).val

theorem symCode_injective [Fintype A] : Function.Injective (symCode (A:=A)) :=
  fun _ _ h => (Fintype.equivFin A).injective (Fin.ext h)

theorem symCode_lt [Fintype A] (a : A) : symCode a < Fintype.card A :=
  (Fintype.equivFin A a).isLt

def encodeBus [Fintype A] (x : Bus A m) : List ℕ := List.ofFn fun i => symCode (x i)

theorem encodeBus_length [Fintype A] (x : Bus A m) : (encodeBus x).length = m :=
  List.length_ofFn

theorem encodeBus_injective [Fintype A] :
    Function.Injective (encodeBus (A:=A) (m:=m)) := by
  intro x y h
  have he := List.ofFn_injective h
  exact funext fun i => symCode_injective (congrFun he i)

@[simp] theorem encodeBus_eq [Fintype A] {x y : Bus A m} :
    encodeBus x = encodeBus y ↔ x = y := encodeBus_injective.eq_iff

def encodeSnapshot [Fintype T] [Fintype V] (s : Snapshot T V m b) : SnapshotCode :=
  (encodeBus s.1,s.2.1,s.2.2.1,fun j => encodeBus (s.2.2.2 j))

theorem encodeSnapshot_injective [Fintype T] [Fintype V] :
    Function.Injective (encodeSnapshot (T:=T) (V:=V) (m:=m) (b:=b)) := by
  rintro ⟨x,a,b,y⟩ ⟨x',a',b',y'⟩ h
  simp only [encodeSnapshot,Prod.mk.injEq,encodeBus_eq] at h
  exact Prod.ext h.1 (Prod.ext h.2.1 (Prod.ext h.2.2.1
    (funext fun j => encodeBus_injective (congrFun h.2.2.2 j))))

@[simp] theorem encodeSnapshot_eq [Fintype T] [Fintype V] {x y : Snapshot T V m b} :
    encodeSnapshot x = encodeSnapshot y ↔ x = y := encodeSnapshot_injective.eq_iff

variable [Fact p.Prime]

def snapshot (q : Device p t k L b I) (d : Digits m) (hm : 0 < m)
    (z : Bits (count m t k (slots p) b)) :=
  gather hm (query p q d (random m t k (slots p) b z))

theorem snapshot_deal (q : Device p t k L b I) (d : Digits m) (hm : 0 < m)
    (x : Fields (span p (Runtime.width m t k)) b) (c : Digits 2) :
    snapshot q d hm ((random m t k (slots p) b).symm (deal p m t k b (x,c))) =
      gather hm (query p q d (deal p m t k b (x,c))) := by
  rw [snapshot,Equiv.apply_symm_apply]

theorem snapshot_incidence (q : Device p t k L b I) (d : Digits m) (hm : 0 < m)
    (x : Fields (span p (Runtime.width m t k)) b) (c c' : Digits 2) :
    snapshot q d hm ((random m t k (slots p) b).symm (deal p m t k b (x,c))) =
    snapshot q d hm ((random m t k (slots p) b).symm (deal p m t k b (x,c'))) := by
  rw [snapshot_deal,snapshot_deal]
  apply congrArg (gather hm)
  funext j
  rw [query_law,query_law]

end LinearTest.Time.Clock
