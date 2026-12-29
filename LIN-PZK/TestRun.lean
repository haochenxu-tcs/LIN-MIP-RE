import TestResample
import ResampleTime
import Mathlib.Data.List.Count

/-!
# Executing the compact test sampler on finite encodings

An injective encoding preserves complete tests, including every occurrence
of a repeated letter. The executable sampler sees only encoded words, a
bound on their comparison and copy cost, and a routine that emits a word
and its cost on a source tape. All binary indices are little endian.
-/

namespace PZK.ResampleList

variable {U V : Type*} [DecidableEq U] [DecidableEq V] {f : U → V}
  (hf : Function.Injective f) (xs : List U)
include hf

theorem bits_map : bits (xs.map f) = bits xs := by
  rw [bits,bits,List.dedup_map_of_injective hf,List.length_map]

theorem copies_map (v : U) : copies (xs.map f) (f v) = copies xs v := by
  simp only [copies,scale,List.dedup_map_of_injective hf,List.length_map,
    List.count_map_of_injective xs f hf]

theorem packed_map : packed (xs.map f) = (packed xs).map f := by
  rw [packed,packed,List.dedup_map_of_injective hf,List.flatMap_map,List.map_flatMap]
  simp only [Function.comp_def,List.map_replicate,copies_map hf]

theorem lookup_map (v : U) (j : ℕ) :
    lookup (xs.map f) (f v) j = f (lookup xs v j) := by
  rw [lookup,lookup,packed_map hf,List.getElem?_map]
  cases (packed xs)[j]? <;> rfl

end PZK.ResampleList

namespace PZK.TestRun
open LinearTest LinearTest.Parity PZK.ResampleList PZK.TestResample
open scoped Classical
variable {R : Type} [DecidableEq R] {t : ℕ}
    (src : Bits t → R × ℕ) (width : ℕ)

/-- Query every source tape in numerical order. -/
def calls : List (R × ℕ) :=
  List.ofFn fun i : Fin (2^t) => src ((index t).symm i)

def words : List R := (calls src).map Prod.fst

/-- The default is read from the source at the all-zero tape. -/
def initial : R × ℕ := src (fun _ => false)

/-- In addition to the source calls, pay for enumeration by unary
indices of size at most 2^t, and copying each result. -/
def overhead (n w : ℕ) := (n+1) * (n+w+8)

def callCost : ℕ :=
  ((calls src).map Prod.snd).sum + (initial src).2 + overhead (2^t) width

/-- Return the required tape length, the selected code and the cost.
Preparation is shared between the length and the selected code. -/
def run (z : Binary.B) : (ℕ × R) × ℕ :=
  let all := calls src
  let a := initial src
  let p := prepare width (all.map Prod.fst)
  let i := decode z
  let r := selectRow width a.1 p.1.2 i.1
  ((p.1.1,r.1),(all.map Prod.snd).sum + a.2 + overhead (2^t) width + (i.2 + (p.2 + r.2)))

omit [DecidableEq R] in
theorem words_length : (words src).length = 2^t := by
  rw [words,List.length_map,calls,List.length_ofFn]

theorem run_eq (z : Binary.B) :
    run src width z =
      ((ResampleList.bits (words src),(ResampleList.run width (words src) (initial src).1 z).1),
        callCost src width + (ResampleList.run width (words src) (initial src).1 z).2) := by
  have h : (prepare width (words src)).1.1 = ResampleList.bits (words src) := by rw [prepare_eq]
  rw [← h]
  rfl

variable {I : Type} (w : Bits t → Test I)
    {code : Test I → R} (hc : Function.Injective code)
    (h : ∀ z, (src z).1 = code (w z))

include h

omit [DecidableEq R] in
theorem words_eq : words src = (table w).map code := by
  rw [words,calls,table,List.map_ofFn,List.map_ofFn]
  exact congrArg List.ofFn (funext fun i => h _)

include hc

theorem tape : ResampleList.bits (words src) = Nat.clog 2 (m w) + 1 := by
  rw [words_eq src w h,bits_map hc,bits_table]

theorem support : (words src).dedup.length = m w := by
  rw [words_eq src w h,List.dedup_map_of_injective hc,List.length_map]
  have hs : (table w).toFinset = Finset.univ.image w := by
    ext v
    simp only [List.mem_toFinset,mem_table,Finset.mem_image,Finset.mem_univ,true_and,eq_comm]
  rw [← List.card_toFinset,hs,m]

theorem run_exact (z : Bits (Nat.clog 2 (m w) + 1)) :
    (run src width (List.ofFn z)).1 = (Nat.clog 2 (m w) + 1,code (compact w z)) := by
  rw [run_eq,tape src w hc h,ResampleList.run_eq,words_eq src w h]
  have h₀ : (initial src).1 = code (first w) := h _
  rw [h₀,lookup_map hc,val_eq]
  rfl

end PZK.TestRun

namespace PZK.TestRun
open LinearTest LinearTest.Parity PZK.TestResample Finset
open scoped Classical BigOperators

theorem tape_bounds {I : Type} {t : ℕ} (w : Bits t → Test I) :
    0 < m w ∧ m w ≤ 2^t ∧ Nat.clog 2 (m w) + 1 ≤ t + 1 ∧
      2^(Nat.clog 2 (m w) + 1) < 4 * m w := by
  have hp : 0 < m w := card_pos.mpr (univ_nonempty.image w)
  have hs : m w ≤ 2^t := card_image_le.trans_eq (card_univ.trans (bit_card _))
  refine ⟨hp,hs,Nat.succ_le_succ ((Nat.le_pow_iff_clog_le (by decide)).mp hs),?_⟩
  cases he : Nat.clog 2 (m w) with
  | zero => norm_num; omega
  | succ k =>
    have hh : ¬ m w ≤ 2 ^ k := fun h => Nat.not_succ_le_self k
      (he.symm.le.trans ((Nat.le_pow_iff_clog_le (by decide : 1 < (2:ℕ))).mp h))
    rw [pow_succ,pow_succ]
    omega

variable {R : Type} {t : ℕ} (src : Bits t → R × ℕ) (width c : ℕ)

def budget (n width c : ℕ) := (n+1)*c + overhead n width + ResampleList.clock n width

theorem callCost_le (hc : ∀ z, (src z).2 ≤ c) :
    callCost src width ≤ (2^t+1)*c + overhead (2^t) width := by
  rw [callCost,calls,List.map_ofFn,List.sum_ofFn,Nat.succ_mul]
  have h := sum_le_sum (s := univ) fun i : Fin (2^t) => fun _ => hc ((index t).symm i)
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at h
  exact Nat.add_le_add_right (Nat.add_le_add h (hc _)) _

variable [DecidableEq R]

theorem run_le (hc : ∀ z, (src z).2 ≤ c) (z : Binary.B)
    (hz : z.length = ResampleList.bits (words src)) :
    (run src width z).2 ≤ budget (2^t) width c := by
  have h := ResampleList.run_le width (words src) (initial src).1 z hz
  rw [words_length] at h
  rw [run_eq]
  exact Nat.add_le_add (callCost_le src width c hc) h

private theorem product_bounded {f g : Word → ℕ}
    (hf : Binary.Bounded f) (hg : Binary.Bounded g) :
    Binary.Bounded (fun x => f x * g x) := by
  obtain ⟨a,b,hf⟩ := hf
  obtain ⟨c,d,hg⟩ := hg
  refine ⟨a*c,b+d,fun x => ?_⟩
  rw [pow_add]
  exact (Nat.mul_le_mul (hf x) (hg x)).trans_eq (by ring)

theorem budget_bounded {N W C : Word → ℕ}
    (hn : Binary.Bounded N) (hw : Binary.Bounded W) (hc : Binary.Bounded C) :
    Binary.Bounded (fun x => budget (N x) (W x) (C x)) := by
  have h (a : ℕ) : Binary.Bounded (fun _ => a) := ⟨a,0,fun _ => by simp⟩
  have hs := hn.add (h 1)
  exact ((product_bounded hs hc).add (product_bounded hs ((hn.add hw).add (h 8)))).add
    (ResampleList.clock_bounded hn hw)

section
variable {U V : Word → Type} [∀ x, DecidableEq (V x)]
    {T W C : Word → ℕ} (gen : ∀ x, Bits (T x) → V x × ℕ)
    (ht : Binary.Bounded (fun x => 2^(T x))) (hw : Binary.Bounded W) (hc : Binary.Bounded C)
    (hgen : ∀ x z, (gen x z).2 ≤ C x)
include ht hw hc hgen

/-- Polynomial cost for the full enumerator and lookup, uniform in every
legal string of random bits. The source alphabet can depend on the input. -/
theorem polynomial :
    ∃ a d : ℕ, ∀ x z, z.length = ResampleList.bits (words (gen x)) →
      (run (gen x) (W x) z).2 ≤ a * (x.length+1)^d := by
  obtain ⟨a,d,h⟩ := budget_bounded ht hw hc
  exact ⟨a,d,fun x z hz => (run_le _ _ _ (hgen x) z hz).trans (h x)⟩

theorem compile (v : ∀ x, Bits (T x) → Test (U x)) (enc : ∀ x, Test (U x) → V x)
    (hi : ∀ x, Function.Injective (enc x)) (hs : ∀ x z, (gen x z).1 = enc x (v x z)) :
    ∃ a d : ℕ, ∀ x, (words (gen x)).dedup.length = m (v x) ∧
      ∀ z : Bits (Nat.clog 2 (m (v x)) + 1),
        (run (gen x) (W x) (List.ofFn z)).1 =
          (Nat.clog 2 (m (v x)) + 1,enc x (compact (v x) z)) ∧
        (run (gen x) (W x) (List.ofFn z)).2 ≤ a * (x.length+1)^d := by
  obtain ⟨a,d,h⟩ := polynomial gen ht hw hc hgen
  refine ⟨a,d,fun x => ⟨support _ _ (hi x) (hs x),fun z =>
    ⟨run_exact _ _ _ (hi x) (hs x) z,h x _ ?_⟩⟩⟩
  rw [List.length_ofFn,tape (gen x) (v x) (hi x) (hs x)]

end
end PZK.TestRun
