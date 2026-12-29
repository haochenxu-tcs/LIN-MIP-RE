import MessageField
import Mathlib.Data.Nat.Log

/-! The exact binary extension field and distance of the manuscript's code (23). -/

noncomputable section
namespace PZK.Message

open Finset

/-- Each symbol or position has exactly eight base-L coordinates. -/
def address (L : ℕ) (a : Fin (L^8)) (u : Fin 8) : Fin L :=
  ⟨digit L a.val u.val, Nat.mod_lt _ (by
    by_contra! h
    have ha : 0 < L^8 := lt_of_le_of_lt (Nat.zero_le _) a.isLt
    rw [show L = 0 by omega] at ha
    simp at ha)⟩

theorem address_reconstruct (L : ℕ) (a : Fin (L^8)) :
    (∑ u : Fin 8, (address L a u).val * L^u.val) = a.val := by
  exact (Fin.sum_univ_eq_sum_range (fun i => digit L a.val i * L^i) 8).trans
    (expand_digits a.isLt)

theorem address_inj (L : ℕ) : Function.Injective (address L) := by
  intro a b eq
  apply Fin.ext
  exact digits_ext a.isLt b.isLt (fun i hi => congrArg Fin.val (congrFun eq ⟨i,hi⟩))

variable (L : ℕ) (h : ∃ d : ℕ, 0 < d ∧ L = 2^d)

include h in
theorem side_lower : 2 ≤ L := by
  obtain ⟨d,hd,rfl⟩ := h
  exact Nat.le_pow hd

include h in
theorem count_lower : 2 ≤ L^8 := (side_lower L h).trans (Nat.le_pow (by decide))

include h in
theorem log_pos : 0 < Nat.log 2 (L^8) := by
  obtain ⟨d,hd,rfl⟩ := h
  rw [← pow_mul, Nat.log_pow (by decide)]
  exact Nat.mul_pos hd (by decide)

include h in
theorem count_log : L^8 = 2 ^ Nat.log 2 (L^8) := by
  obtain ⟨d,hd,rfl⟩ := h
  rw [← pow_mul, Nat.log_pow (by decide)]

abbrev SymbolField := BinaryField (Nat.log 2 (L^8)) (log_pos L h)

/-- Reindex the bit polynomial basis by symbols in the manuscript's alphabet. -/
def alphabet : Fin (L^8) ≃ SymbolField L h :=
  (finCongr (count_log L h)).trans (iota _ (log_pos L h))

/-- Polynomial evaluation code (23) with N = L^8 and k = N/2. -/
def code (Y : ℕ) (j : Fin (L^8)) : Fin (L^8) :=
  letI : NeZero (L^8) := ⟨(lt_of_lt_of_le (by decide : 0 < 2) (count_lower L h)).ne'⟩
  word (alphabet L h) (L^8/2) Y j

/-- No reindexing of symbols occurs other than the binary basis map. -/
theorem code_eq (Y : ℕ) (j : Fin (L^8)) :
    code L h Y j = (alphabet L h).symm
      (∑ i ∈ range (L^8/2), alphabet L h
        ⟨digit (L^8) Y i, Nat.mod_lt _ (lt_of_lt_of_le (by decide) (count_lower L h))⟩ *
          alphabet L h j ^ i) := by
  letI : NeZero (L^8) := ⟨(lt_of_lt_of_le (by decide : 0 < 2) (count_lower L h)).ne'⟩
  exact word_eq (alphabet L h) (L^8/2) Y j

theorem distance {Y E : ℕ} (hY : Y < (L^8)^(L^8/2)) (hE : E < (L^8)^(L^8/2))
    (hne : Y ≠ E) :
    (univ.filter (fun j : Fin (L^8) => code L h Y j = code L h E j)).card < L^8/2 := by
  letI : NeZero (L^8) := ⟨(lt_of_lt_of_le (by decide : 0 < 2) (count_lower L h)).ne'⟩
  exact agreement_lt (alphabet L h) (Nat.div_pos (count_lower L h) (by decide)) hY hE hne

theorem bind {Y E : ℕ} (hY : Y < (L^8)^(L^8/2)) (hE : E < (L^8)^(L^8/2))
    (hmany : L^8/2 ≤ (univ.filter (fun j : Fin (L^8) => code L h Y j = code L h E j)).card) :
    Y = E := by
  by_contra hne
  exact not_le_of_gt (distance L h hY hE hne) hmany

theorem bind_on {Y E : ℕ} (hY : Y < (L^8)^(L^8/2)) (hE : E < (L^8)^(L^8/2))
    (s : Finset (Fin (L^8))) (hmany : L^8/2 ≤ s.card)
    (hs : ∀ j ∈ s, code L h Y j = code L h E j) : Y = E := by
  apply bind L h hY hE
  exact hmany.trans (card_le_card fun j hj => mem_filter.mpr ⟨mem_univ _, hs j hj⟩)

theorem code_inj :
    Function.Injective (fun a : Fin ((L^8)^(L^8/2)) => code L h a.val) := by
  intro a b eq
  exact Fin.ext (bind_on L h a.isLt b.isLt univ
    (by rw [card_univ, Fintype.card_fin]; exact Nat.div_le_self _ _)
    (fun j _ => congrFun eq j))

end PZK.Message
