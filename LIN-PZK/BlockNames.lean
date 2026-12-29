import RowData
import Sampling
import LinearTest.Game
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Sets

/-!
# Positive rows and global variable names of the transformed game

`Public G` is an image, so two occurrences of the same unordered pair of
shares refer to one Bob question even when their orders differ.
-/
noncomputable section
namespace PZK.Blocks
open LinearTest.Game PZK.Labels PZK.Sampling
open scoped Classical

abbrev Support (G : LCS) := ↥(Set.range G.draw)

def base (G : LCS) (t : Tape G.tape) : Support G := ⟨G.draw t,t,rfl⟩

theorem base_surj (G : LCS) : Function.Surjective (base G) := by
  rintro ⟨_, t, rfl⟩
  exact ⟨t,rfl⟩

def data (G : LCS) : Rows (Support G) (Fin G.vars) where
  k r := G.arity r.val
  pos r := G.positive r.val
  entry r := G.port r.val
  inj r _ _ h := G.distinct r.val h

abbrev Ix (G : LCS) (r : Support G) := Index (data G) r
abbrev Pairs (G : LCS) (r : Support G) :=
  {p : Ix G r × Ix G r // p.1.val < p.2.val}
abbrev Slot (G : LCS) (r : Support G) := Ix G r ⊕ Pairs G r
abbrev Row (G : LCS) := NewRow (Slot G)
abbrev Name (G : LCS) := Var (data G)
abbrev Items (G : LCS) := Option (Σ r : Support G, Ix G r ⊕ Slot G r)

def singleName (G : LCS) (r : Support G) (i : Ix G r) : Name G :=
  .single (atIndex (data G) r i)

def pairName (G : LCS) (r : Support G) (p : Pairs G r) : Name G :=
  pairVar (atIndex (data G) r p.val.1) (atIndex (data G) r p.val.2)
    (fun e => (Nat.ne_of_lt p.property) (congrArg Fin.val (atIndex_inj _ _ e)))

def item (G : LCS) : Items G → Name G
  | none => .zero
  | some ⟨r,.inl i⟩ => singleName G r i
  | some ⟨r,.inr (.inl i)⟩ => .cycle r i
  | some ⟨r,.inr (.inr p)⟩ => pairName G r p

abbrev Public (G : LCS) := ↥(Set.range (item G))

end PZK.Blocks
