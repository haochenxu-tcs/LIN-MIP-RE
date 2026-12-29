import DeckDecode
import InputBudget

/-!
# Running the sparse multiplication branch

The list branch builds one address list and runs the greedy search once,
saving all factors and products. Matrix enumeration uses nine base-2L
digits and the determinant filter. Selection uses the numerical slot
decoder, including the padding interval at the end.
-/

noncomputable section
namespace PZK.Input.Index.Budget
open LinearTest LinearTest.Parity LinearTest.Test Multiply SparseOp
open Finset
open scoped Classical BigOperators
set_option maxHeartbeats 450000
set_option synthInstance.maxSize 8192
set_option Elab.async false

abbrev AddressSource := ∀ w : Instance, ListKey → Fin (Address.count w.m) → Group w × ℕ

namespace DeckWork

variable (src : AddressSource)
  (ok : ∀ w j i, (src w j i).1 = addresses w j i)
  (w : Instance)

abbrev N := Address.count w.m

def load (j : ListKey) := List.ofFn (src w j)

def fetch (j : ListKey) (i : Fin (N w)) : Group w :=
  (((load src w j)[i.val]?).getD (1,0)).1

def build (j : ListKey) := SparseMatch.run (enum w) (fetch src w j) (N w)

def pair (j : ListKey) (i : Fin (N w)) : Group w × Group w :=
  ((build src w j).1.reverse[i.val]?).getD (1,1)

include ok in
theorem fetch_eq (j : ListKey) : fetch src w j = addresses w j := by
  funext i
  simp only [fetch,load,List.getElem?_ofFn,dif_pos i.isLt,Option.getD_some]
  exact ok w j i

include ok in
theorem pair_eq (j : ListKey) (i : Fin (N w)) :
    pair src w j i = (factors w j i,addresses w j i * factors w j i) := by
  rw [pair,build,fetch_eq src ok]
  exact congrArg (fun o : Option (Group w × Group w) => o.getD (1,1)) (search_spec w j i)

def calls (j : ListKey) := ((load src w j).map Prod.snd).sum

/-- One unit here is a bounded-size matrix comparison, product, inverse,
list probe or cell copy. The factor search charges all past comparisons.
There are at most N+1 full address scans and two further scans for
reversal and lookup of the chosen factor. -/
def units (j : ListKey) :=
  (build src w j).2 + (N w + 3)*(N w + 1) + 8

variable (H : Type) (name : Generator → IndexedTape.Letter Key (Group w) H)
abbrev Slot := Deck.Slot (Group w) Generator ListKey (depth w)
abbrev Result := Test (IndexedTape.Letter Key (Group w) H) × ℕ
abbrev Tape := Bits (Deck.extra Generator ListKey + depth w)

/-- The nine coordinates of a group element are residues modulo 2L.
A tape number and matrix scan index also have linearly bounded bit
length. Each bounded matrix operation uses fixed dimension three. -/
def weight :=
  1024 * (Deck.extra Generator ListKey + 32)^2 * (w.m + 1)^2

/-- Shared setup counts every candidate determinant, a traversal of
the filtered list, numerical tape decoding, and the fixed operations on
the anchor or single-product branches. -/
def setup :=
  (Fintype.card (AddressGroup.Candidate (Address.level w.m+1)) +
    (enum w).length + (Deck.extra Generator ListKey + depth w) + 32) * weight w

def sample : Option (Slot w) → Result w H
  | none => (.raw [],0)
  | some (.inl (a,g)) => (.raw (mulWord (IndexedTape.ext Key H) (gen w a) g),0)
  | some (.inr (.inl b,_)) => (.raw (anchorWord (name b) (IndexedTape.ext Key H (gen w b))),0)
  | some (.inr (.inr j,i)) =>
    let u := fetch src w j i
    let t := (pair src w j i).1
    (.raw (mulWord (IndexedTape.ext Key H) u t),calls src w j + units src w j * weight w)

def run (z : Tape w) : Result w H :=
  let i := AddressGroup.slotRead Generator ListKey (Address.level w.m+1) (depth w) z
  let a := sample src w H name i
  (a.1,setup w + a.2)

include ok in
theorem sample_eq (i : Option (Slot w)) :
    (sample src w H name i).1 = .raw (i.elim [] (Deck.entry
      (IndexedTape.ext Key H) (gen w) name (addresses w) (factors w))) := by
  rcases i with _ | ((_ | ⟨_ | j,k⟩))
  · rfl
  · rfl
  · rfl
  · rw [sample,fetch_eq src ok,pair_eq src ok]
    rfl

include ok in
theorem run_eq (z : Tape w) :
    (run src w H name z).1 = Deck.tape (slots w)
      (Deck.entry (IndexedTape.ext Key H) (gen w) name (addresses w) (factors w)) z := by
  simp only [run,sample_eq src ok]
  exact AddressGroup.slotRead_tape Generator ListKey _ _ (AddressGroup.card_E w.m) _ z


/-- Width of all unrestricted matrix codes used during the scan. -/
theorem scan_width (z : AddressGroup.Candidate (Address.level w.m+1)) :
    z.val.size ≤ 18*(w.m+1) := by
  have hz : z.val < 2^((Address.level w.m+1)*9) := by rw [pow_mul]; exact z.isLt
  exact (Nat.size_le.mpr hz).trans (by have := level_upper w.m; omega)

theorem group_width (g : Group w) (i j : Fin 3) :
    (g.val i j).val.size ≤ 2*(w.m+1) :=
  (Nat.size_le.mpr (ZMod.val_lt _)).trans (by have := level_upper w.m; omega)

theorem index_width (z : Tape w) :
    (TestResample.index _ z).val.size ≤ (Deck.extra Generator ListKey + 8)*(w.m+1) := by
  refine (Nat.size_le.mpr (TestResample.index _ z).isLt).trans ?_
  unfold depth
  rw [Nat.add_mul]
  exact Nat.add_le_add (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    (Nat.mul_le_mul_left _ (level_upper _))

def Poly (f : Instance → ℕ) := ∃ a d : ℕ, ∀ u, f u ≤ a * (u.m+1)^d

theorem Poly.const (a : ℕ) : Poly (fun _ => a) := ⟨a,0,fun _ => by simp⟩

theorem Poly.add {f g : Instance → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun w => f w + g w) := by
  obtain ⟨a,d,hf⟩ := hf
  obtain ⟨b,e,hg⟩ := hg
  refine ⟨a+b,d+e,fun w => ?_⟩
  rw [Nat.add_mul]
  exact Nat.add_le_add ((hf w).trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_add_right _ _))))
    ((hg w).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_add_left _ _))))

theorem Poly.mul {f g : Instance → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun w => f w * g w) := by
  obtain ⟨a,d,hf⟩ := hf
  obtain ⟨b,e,hg⟩ := hg
  refine ⟨a*b,d+e,fun w => ?_⟩
  rw [pow_add]
  exact (Nat.mul_le_mul (hf w) (hg w)).trans_eq (by ring)

theorem Poly.pow {f : Instance → ℕ} (hf : Poly f) (k : ℕ) :
    Poly (fun w => (f w)^k) := by
  obtain ⟨a,d,hf⟩ := hf
  exact ⟨a^k,d*k,fun w => by rw [pow_mul,← mul_pow]; exact Nat.pow_le_pow_left (hf w) _⟩

theorem N_poly : Poly N := ⟨1024,1,fun w => by rw [pow_one]; exact Work.count_upper _⟩

theorem weight_poly : Poly weight := ⟨_,2,fun _ => le_rfl⟩

theorem setup_poly : Poly setup := by
  have h₁ : Poly (fun w => Fintype.card
      (AddressGroup.Candidate (Address.level w.m+1))) := by
    refine ⟨2048^9,9,fun w => ?_⟩
    change Fintype.card (Fin ((2^(Address.level w.m+1))^9)) ≤ _
    rw [Fintype.card_fin,pow_succ' 2 (Address.level w.m),← mul_pow]
    apply Nat.pow_le_pow_left
    have he := Work.count_upper w.m
    rw [Address.count_eq] at he
    have hl : Address.side w.m ≤ (Address.side w.m)^8 := Nat.le_self_pow (by decide) _
    unfold Address.side at hl he
    omega
  have h₂ : Poly (fun w => (enum w).length) := by
    simp only [enum_length]
    exact (Poly.const 168).mul N_poly
  have h₃ : Poly depth :=
    ⟨8,1,fun _ => by rw [pow_one]; exact Nat.mul_le_mul_left _ (level_upper _)⟩
  exact ((((h₁.add h₂).add ((Poly.const _).add h₃)).add (Poly.const _)).mul weight_poly)

def maxUnits (w : Instance) :=
  336*(N w)^3 + 2*(N w)^2 + N w + (N w + 3)*(N w + 1) + 8

theorem units_le (j : ListKey) : units src w j ≤ maxUnits w := by
  apply Nat.add_le_add_right
  apply Nat.add_le_add_right
  exact SparseMatch.cubic_charge (enum w) (fetch src w j) (enum_length w)

theorem units_poly : Poly maxUnits := by
  have h := ((Poly.const 336).mul (N_poly.pow 3)).add ((Poly.const 2).mul (N_poly.pow 2))
  exact ((h.add N_poly).add ((N_poly.add (Poly.const 3)).mul (N_poly.add (Poly.const 1)))).add
    (Poly.const 8)

variable {a d : ℕ} (hc : ∀ u j i, (src u j i).2 ≤ a * (u.m+1)^d)
include hc in
theorem calls_le (j : ListKey) : calls src w j ≤ N w * (a * (w.m+1)^d) := by
  rw [calls,load,List.map_ofFn,List.sum_ofFn]
  refine (sum_le_sum (s := univ) (fun i _ => hc w j i)).trans ?_
  simp [N]

include hc in
theorem sample_le (i : Option (Slot w)) :
    (sample src w H name i).2 ≤ N w * (a * (w.m+1)^d) + maxUnits w * weight w := by
  rcases i with _ | ((_ | ⟨_ | j,k⟩))
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · exact Nat.add_le_add (calls_le src w hc j)
      (Nat.mul_le_mul_right _ (units_le src w j))

include hc in
theorem run_le :
    ∃ k e : ℕ, ∀ (w : Instance) (H : Type) (name : Generator → IndexedTape.Letter Key (Group w) H)
      (z : Tape w), (run src w H name z).2 ≤ k*(w.m+1)^e := by
  have ha : Poly (fun w => a * (w.m+1)^d) := ⟨a,d,fun _ => le_rfl⟩
  obtain ⟨k,e,h⟩ := setup_poly.add ((N_poly.mul ha).add (units_poly.mul weight_poly))
  exact ⟨k,e,fun w H name z => (Nat.add_le_add_left (sample_le src w H name hc _) _).trans
    (h w)⟩

end DeckWork
end PZK.Input.Index.Budget
