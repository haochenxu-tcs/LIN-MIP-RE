import Local
import Advance.CanonGeneral

namespace PZK
open LinearTest.Game LinearTest.Canon

/-- An uncompressed local record of one row, with the source tape in the
high bits and an eight-bit independent selector in the low bits. The public
names can be compressed by enumeration of the records, as in Canon.rep. -/
structure Compiled (T : Table) (G : LCS) (h : ArityFour G) (S : Sampler) : Prop where
  tape : S.tape = G.tape + 8
  name : ∀ j, S.name j = [(readRow T G h j).name]
  label : ∀ j a, S.label j a =
    [(readRow T G h j).label ⟨a%4, Nat.mod_lt _ (by decide)⟩]
  single : ∀ j, S.single j = (readRow T G h j).single
  rhs : ∀ j, S.rhs j = (readRow T G h j).rhs

end PZK
