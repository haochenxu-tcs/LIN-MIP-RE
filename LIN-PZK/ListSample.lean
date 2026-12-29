import ListArith

/-!
# Exact list resampling on stacks

Deduplication keeps the same representatives in the same order as
List.dedup. Each copy count is evaluated against the original list.
Only a bounded count is expanded to unary. The lookup index may be any
binary integer, including one past the packed part of the table.
-/

namespace Bridge
open Fast
open PZK.ResampleList
set_option maxHeartbeats 850000
set_option Elab.async false

namespace Lists
variable {A : Type} [DecidableEq A]

theorem scale_le (xs : List A) : scale xs ≤ 2 * (xs.length + 1) := by
  have h : xs.dedup.length ≤ xs.length := (List.dedup_sublist xs).length_le
  unfold scale
  by_cases hp : 1 < xs.dedup.length
  · have hh := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hp
    have he := Nat.clog_pos (by decide : 1 < 2) hp
    conv_lhs => rw [← Nat.succ_pred_eq_of_pos he,pow_succ]
    omega
  · have he : Nat.clog 2 xs.dedup.length ≤ 0 :=
      (Nat.le_pow_iff_clog_le (by decide : 1 < 2)).mp (by simp; omega)
    rw [Nat.eq_zero_of_le_zero he,pow_zero]
    omega

theorem copies_le (xs : List A) (a : A) :
    copies xs a ≤ 2 * (xs.length + 1) * xs.length + xs.length :=
  (Nat.div_le_self _ _).trans (Nat.add_le_add (Nat.mul_le_mul (scale_le xs)
    List.count_le_length) (Nat.sub_le _ _))

end Lists

namespace W
open Lists

variable {e : Env} {A : Type} [DecidableEq A] {E : A → Word}
    {xs : e.X → List A} {d : e.X → A} {i : e.X → ℕ}

theorem bitsList (he : Function.Injective E)
    (h : W e (fun x => encode E (xs x))) : N e (fun x => bits (xs x)) :=
  (h.dedup he).listLen.bin.clog2.add (.const 1)

theorem copyCount (he : Function.Injective E)
    (h : W e (fun x => encode E (xs x))) (ha : W e (fun x => E (d x))) :
    U e (fun x => copies (xs x) (d x)) := by
  have hl := h.listLen.bin
  have hn := (h.dedup he).listLen
  have hc : N e (fun x => scale (xs x)) :=
    (N.const 2).pow hn.bin.clog2 (hn.bound.below (fun _ =>
      (Nat.le_pow_iff_clog_le (by decide : 1 < 2)).mp Nat.lt_two_pow_self.le))
  have ht : N e (fun x => copies (xs x) (d x)) :=
    ((hc.mul (h.count he ha).bin).add (hl.sub (.const 1))).div hl
  have hb := h.listLen.bound
  exact ht.unary (((((Small.const 2).mul (hb.add (.const 1))).mul hb).add hb).below
    (fun x => copies_le _ _))

theorem packedList (he : Function.Injective E)
    (h : W e (fun x => encode E (xs x))) : W e (fun x => encode E (packed (xs x))) := by
  have hp : W e (fun x => encode (encode E) ((xs x).dedup.map
      (fun a => List.replicate (copies (xs x) a) a))) := by
    apply (h.dedup he).mapWith (fun x a => List.replicate (copies (xs x) a) a)
    intro z _ a ha
    have hc := (h.up (fun x => (xs x).dedup.length) z).copyCount he ha
    exact ha.repeatCode hc
  exact hp.flatten.congr (fun x => by simp only [packed,List.flatMap_def])

theorem resample (he : Function.Injective E) (h : W e (fun x => encode E (xs x)))
    (hd : W e (fun x => E (d x))) (hi : N e i) :
    W e (fun x => E (lookup (xs x) (d x) (i x))) :=
  (h.packedList he).getDefault hi hd

end W
end Bridge

