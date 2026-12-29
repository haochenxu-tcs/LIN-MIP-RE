import LinearTest.Test
import LinearTest.BitTable
import ResampleList

/-!
# Resampling tests before compiling words into parity games

The source distribution includes one test per tape. Equality compares the
whole test, including the order of its words and the polarities of its
letters. The default for unused slots is the test on the all-zero tape.
-/

namespace PZK.TestResample
open LinearTest LinearTest.Parity Finset PZK.ResampleList
open scoped BigOperators Classical

/-- A numerical index reads bit zero first. Both directions are explicit,
including the case of a zero-bit source. -/
def index (t : ℕ) : Bits t ≃ Fin (2 ^ t) where
  toFun z := ⟨(BitVec.ofBoolListLE (List.ofFn z)).toNat,
    by simpa using (BitVec.ofBoolListLE (List.ofFn z)).isLt⟩
  invFun i j := i.val.testBit j.val
  left_inv z := by
    funext j
    change (BitVec.ofBoolListLE (List.ofFn z)).toNat.testBit j.val = z j
    rw [BitVec.testBit_toNat,BitVec.getLsb_ofBoolListLE,List.getD_eq_getElem?_getD,
      List.getElem?_ofFn,dif_pos j.isLt]
    rfl
  right_inv i := by
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases h : j < t
    · change (BitVec.ofBoolListLE (List.ofFn (fun a : Fin t => i.val.testBit a.val))).toNat.testBit j = _
      rw [BitVec.testBit_toNat,BitVec.getLsb_ofBoolListLE,List.getD_eq_getElem?_getD,
        List.getElem?_ofFn,dif_pos h]
      rfl
    · have hi : i.val < 2^j := i.isLt.trans_le (Nat.pow_le_pow_right (by decide) (le_of_not_gt h))
      change (BitVec.ofBoolListLE (List.ofFn (fun a : Fin t => i.val.testBit a.val))).toNat.testBit j = _
      rw [BitVec.testBit_toNat,BitVec.getLsb_ofBoolListLE,List.getD_eq_getElem?_getD,
        List.getElem?_ofFn,dif_neg h]
      simp [Nat.testBit_to_div_mod,Nat.div_eq_of_lt hi]

variable {I : Type} {t : ℕ} (w : Bits t → Test I)

noncomputable def m : ℕ := (univ.image w).card

def table : List (Test I) :=
  List.ofFn (fun i : Fin (2 ^ t) => w ((index t).symm i))

def first : Test I := w (fun _ => false)

theorem mem_table (v : Test I) : v ∈ table w ↔ ∃ y, v = w y := by
  rw [table,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨_,rfl⟩
  · rintro ⟨y,rfl⟩
    exact ⟨index t y,congrArg w ((index t).symm_apply_apply y)⟩

theorem first_mem : first w ∈ table w := (mem_table w _).mpr ⟨_,rfl⟩

theorem bits_table : bits (table w) = Nat.clog 2 (m w) + 1 := by
  have h : (table w).toFinset = univ.image w := by
    ext v
    simp only [List.mem_toFinset,mem_table,mem_image,mem_univ,true_and,eq_comm]
  rw [bits,← List.card_toFinset,h,m]

noncomputable def slotsEquiv : Bits (Nat.clog 2 (m w) + 1) ≃ Fin (2 ^ bits (table w)) :=
  (index _).trans (finCongr (congrArg (fun k => 2 ^ k) (bits_table w).symm))

noncomputable def compact (z : Bits (Nat.clog 2 (m w) + 1)) : Test I :=
  lookup (table w) (first w) (index _ z).val

theorem member (z : Bits (Nat.clog 2 (m w) + 1)) : ∃ y, compact w z = w y :=
  (mem_table w _).mp (lookup_mem _ _ (first_mem w) _)

theorem support_eq : Set.range (compact w) = Set.range w := by
  ext v
  constructor
  · rintro ⟨z,rfl⟩
    obtain ⟨y,hy⟩ := member w z
    exact ⟨y,hy.symm⟩
  · rintro ⟨y,rfl⟩
    obtain ⟨i,hi⟩ := (ResampleList.support _ _ (first_mem w) _).mpr
      ((mem_table w (w y)).mpr ⟨y,rfl⟩)
    obtain ⟨z,rfl⟩ := (slotsEquiv w).surjective i
    exact ⟨z,hi⟩

theorem source_mean (f : Test I → ℝ) :
    ((table w).map f).sum / (table w).length = 𝔼 z, f (w z) := by
  symm
  refine (Fintype.expect_equiv (index t) _
    (fun i => f (w ((index t).symm i))) ?_).trans ?_
  · intro z
    exact congrArg (fun a => f (w a)) ((index t).symm_apply_apply z).symm
  · rw [Fintype.expect_eq_sum_div_card,Fintype.card_fin,table,List.map_ofFn,List.sum_ofFn,
      List.length_ofFn]
    rfl

theorem compact_mean (f : Test I → ℝ) :
    (𝔼 z, f (compact w z)) =
      𝔼 i : Fin (2 ^ bits (table w)), f (lookup (table w) (first w) i.val) :=
  Fintype.expect_equiv (slotsEquiv w) _ _ (fun _ => rfl)

theorem dominates (f : Test I → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (𝔼 z, f (w z)) / 2 ≤ (𝔼 z, f (compact w z)) := by
  rw [← source_mean,compact_mean]
  exact (guarantee _ _ (first_mem w) f (fun i _ => hf i)).1

theorem perfect (f : Test I → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (𝔼 z, f (w z)) = 0 → (𝔼 z, f (compact w z)) = 0 := by
  rw [← source_mean,compact_mean]
  exact (guarantee _ _ (first_mem w) f (fun i _ => hf i)).2

theorem bounded {n L : ℕ} (h : ∀ z, Test.Bounded n L (w z)) :
    ∀ z, Test.Bounded n L (compact w z) := by
  intro z
  obtain ⟨y,hy⟩ := member w z
  rw [hy]
  exact h y

end PZK.TestResample
