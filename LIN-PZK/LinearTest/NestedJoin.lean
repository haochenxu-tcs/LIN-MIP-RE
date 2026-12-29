import LinearTest.NestedShapes
import LinearTest.TableCells

/-! # Exact encoding of all inner sections into the combined charts

Every inner chart, including the scalar chart, may be chosen separately
at each permitted outer argument. Both round trips preserve all bins.
-/
noncomputable section
namespace LinearTest.Table8
open ChartsRecovery Chart

variable {M : ℕ}

def argEquiv (a : Outer) (b : Kind) :
    ((Fin (depth a) → ZMod M) × (Fin (shape b).width → ZMod M)) ≃
      (Fin (fullShape (a,b)).width → ZMod M) :=
  Fin.appendEquiv (depth a) (shape b).width

def splitArg (a : Outer) (b : Kind) (p : Fin (fullShape (a,b)).width → ZMod M) :=
  (argEquiv a b).symm p

@[simp] theorem split_join (a : Outer) (b : Kind) (x : Fin (depth a) → ZMod M)
    (y : Fin (shape b).width → ZMod M) :
    splitArg a b (joinArg a b x y) = (x,y) :=
  (argEquiv a b).symm_apply_apply (x,y)

@[simp] theorem join_split (a : Outer) (b : Kind) (p : Fin (fullShape (a,b)).width → ZMod M) :
    joinArg a b (splitArg a b p).1 (splitArg a b p).2 = p :=
  (argEquiv a b).apply_symm_apply p

abbrev Joined (M : ℕ) (a : Outer) := ∀ b : Kind, (Fin (fullShape (a,b)).width → ZMod M) → Bin

def packSection (a : Outer) (T : (Fin (depth a) → ZMod M) → Bundle M) : Joined M a :=
  fun b p => T (splitArg a b p).1 b (splitArg a b p).2

def unpackSection (a : Outer) (f : Joined M a) (x : Fin (depth a) → ZMod M) : Bundle M :=
  fun b y => f b (joinArg a b x y)

@[simp] theorem pack_join (a : Outer) (T : (Fin (depth a) → ZMod M) → Bundle M) (b : Kind)
    (x : Fin (depth a) → ZMod M) (y : Fin (shape b).width → ZMod M) :
    packSection a T b (joinArg a b x y) = T x b y := by
  simp only [packSection,split_join]

@[simp] theorem unpack_pack (a : Outer) (T : (Fin (depth a) → ZMod M) → Bundle M) :
    unpackSection a (packSection a T) = T :=
  funext fun x => funext fun b => funext fun y => pack_join a T b x y

@[simp] theorem pack_unpack (a : Outer) (f : Joined M a) :
    packSection a (unpackSection a f) = f := by
  funext b p
  simp only [packSection,unpackSection,join_split]

def sectionEquiv (a : Outer) :
    ((Fin (depth a) → ZMod M) → Bundle M) ≃ Joined M a where
  toFun := packSection a
  invFun := unpackSection a
  left_inv := unpack_pack a
  right_inv := pack_unpack a

theorem pack_read (a : Outer) (T : (Fin (depth a) → ZMod M) → Bundle M)
    (b : Kind) (z : Fin 8 → ZMod M) :
    packSection a T b (reduced M (fullShape (a,b)).v z) =
      T (project a (z 0,z 1)) b (reduced M (shape b).v (last z)) := by
  rw [full_eq,pack_join]

theorem unpack_read (a : Outer) (f : Joined M a) (b : Kind) (z : Fin 8 → ZMod M) :
    f b (reduced M (fullShape (a,b)).v z) =
      unpackSection a f (project a (z 0,z 1)) b (reduced M (shape b).v (last z)) := by
  rw [full_eq]
  rfl

end LinearTest.Table8
