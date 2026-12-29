import AddressGroupSize
import SparseOpDeck
import LinearTest.BitTable

/-!
# Explicit enumeration and fair slots for the sparse products

Enumerate the nine unrestricted entries in residue radix, retaining
exactly the matrices with determinant one. The external group is indexed
by positions in this list. The other two finite alphabets are fixed,
so their numberings are fixed lookup tables independent of the input.
-/

noncomputable section
namespace PZK.AddressGroup
open LinearTest LinearTest.Draw Matrix SparseOp.Deck Parity
open scoped Classical MatrixGroups
set_option maxHeartbeats 250000

abbrev Candidate (m : ℕ) := Fin ((2^m)^9)

def matrix (m : ℕ) (z : Candidate m) : Mat (Residue m) :=
  fun i j => ZMod.finEquiv (2^m) (finFunctionFinEquiv.symm z (finProdFinEquiv (i,j)))

def number (m : ℕ) (A : Mat (Residue m)) : Candidate m :=
  finFunctionFinEquiv fun a =>
    (ZMod.finEquiv (2^m)).symm
      (A ((@finProdFinEquiv 3 3).symm a).1 ((@finProdFinEquiv 3 3).symm a).2)

theorem matrix_number (m : ℕ) (A : Mat (Residue m)) : matrix m (number m A) = A := by
  funext i j
  simp [matrix,number]

theorem number_matrix (m : ℕ) (z : Candidate m) : number m (matrix m z) = z := by
  apply finFunctionFinEquiv.symm.injective
  funext a
  simp [matrix,number]

private theorem fin_val {n : ℕ} [NeZero n] (i : Fin n) : (ZMod.finEquiv n i).val = i.val := by
  cases n with
  | zero => exact (Nat.not_lt_zero _ i.isLt).elim
  | succ => rfl

theorem matrix_entry (m : ℕ) (z : Candidate m) (i j : Fin 3) :
    (matrix m z i j).val = z.val / (2^m)^(j.val + 3*i.val) % (2^m) := by
  rw [matrix,fin_val]
  rfl

def collect (m : ℕ) (z : Candidate m) : Option (GroupAt m) :=
  if h : (matrix m z).det = 1 then some ⟨matrix m z,h⟩ else none

def elements (m : ℕ) : List (GroupAt m) := (List.ofFn id).filterMap (collect m)

theorem complete (m : ℕ) (g : GroupAt m) : g ∈ elements m := by
  refine List.mem_filterMap.mpr ⟨number m g.val,List.mem_ofFn.mpr ⟨_,rfl⟩,?_⟩
  have h : (matrix m (number m g.val)).det = 1 := by rw [matrix_number]; exact g.property
  rw [collect,dif_pos h]
  exact congrArg some (Subtype.ext (matrix_number m g.val))

private theorem unique (m : ℕ) (z : Candidate m) (g : GroupAt m)
    (h : g ∈ collect m z) : z = number m g.val := by
  unfold collect at h
  split at h
  · obtain rfl := Option.mem_some_iff.mp h
    exact (number_matrix m z).symm
  · contradiction

theorem distinct (m : ℕ) : (elements m).Nodup :=
  List.Nodup.filterMap (fun a b g ha hb => (unique m a g ha).trans (unique m b g hb).symm)
    (List.nodup_ofFn.mpr Function.injective_id)

theorem length (m : ℕ) : (elements m).length = Fintype.card (GroupAt m) := by
  have h : (elements m).toFinset = Finset.univ := by
    ext g
    simp [complete]
  rw [← List.toFinset_card_of_nodup (distinct m),h,Finset.card_univ]

def rank (m : ℕ) : GroupAt m ≃ Fin (elements m).length where
  toFun g := ⟨(elements m).idxOf g,List.idxOf_lt_length_iff.mpr (complete m g)⟩
  invFun := (elements m).get
  left_inv _ := List.idxOf_get _
  right_inv i := Fin.ext (List.idxOf_getElem (distinct m) i.val i.isLt)

section Slots
variable (B J : Type) [Fintype B] [Fintype J] (m d : ℕ)

def slotCount := Fintype.card B * (elements m).length +
  (Fintype.card B + Fintype.card J) * 2^d

def order : Slot (GroupAt m) B J d ≃ Fin (slotCount B J m d) :=
  (Equiv.sumCongr
    ((Equiv.prodCongr (Fintype.equivFin B) (rank m)).trans finProdFinEquiv)
    ((Equiv.prodCongr
      ((Equiv.sumCongr (Fintype.equivFin B) (Fintype.equivFin J)).trans finSumFinEquiv)
      (Equiv.refl _)).trans finProdFinEquiv)).trans finSumFinEquiv

theorem fits (hc : Fintype.card (GroupAt m) = 168 * 2^d) :
    slotCount B J m d ≤ 2^(extra B J + d) := by
  rw [slotCount,length,hc,pow_add]
  refine le_trans (le_of_eq ?_) (Nat.mul_le_mul_right (2^d)
    (Nat.le_pow_clog (by decide : 1 < (2:ℕ)) (169 * Fintype.card B + Fintype.card J)))
  ring

def placeSlots (hc : Fintype.card (GroupAt m) = 168 * 2^d) :
    Slot (GroupAt m) B J d ↪ Bits (extra B J + d) :=
  ((order B J m d).toEmbedding.trans (Fin.castLEEmb (fits B J m d hc))).trans
    (Flat.bitsEquiv _).symm.toEmbedding

end Slots
end PZK.AddressGroup
