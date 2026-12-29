import Advance.CanonGame

/-! The semidecision procedure uses primitive recursive access to the
canonical game. Its preprocessing cost may exceed the verifier time bound. -/
noncomputable section
namespace LinearTest.Canon

theorem bits_val (k n : ℕ) :
    (Flat.bitsEquiv k (fun i => Flat.bits n i.val)).val = n % 2^k := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < k
  · have he := Flat.bitsEquiv_apply (fun j : Fin k => Flat.bits n j.val) ⟨i,hi⟩
    rw [Nat.testBit_mod_two_pow]
    simpa [Flat.bits,hi] using he
  · have hk : 2^k ≤ 2^i := Nat.pow_le_pow_right (by decide) (le_of_not_gt hi)
    rw [Nat.testBit_lt_two_pow ((Flat.bitsEquiv k _).isLt.trans_le hk),
      Nat.testBit_mod_two_pow]
    simp [hi]

open Primrec
variable {X : Type} [Primcodable X]

theorem rep_pr {f : X → ℕ → List ℕ} {n i : X → ℕ}
    (hf : Primrec₂ f) (hn : Primrec n) (hi : Primrec i) :
    Primrec fun x => rep (f x) (n x) (i x) := by
  have hp : PrimrecRel (fun x j => f x j = f x (i x)) :=
    Primrec.eq.comp (hf.comp fst snd) (hf.comp fst (hi.comp fst))
  exact nat_findGreatest (nat_sub.comp hn (const 1)) hp

namespace Effective
variable {F : X → Sampler} (h : Effective F)
include h

theorem read : Primrec (fun x : X × ℕ =>
    ((F x.1).game.draw (fun i => Flat.bits x.2 i.val)).val) := by
  have n := Flat.powTwo_pr.comp (h.tape.comp (fst (α:=X) (β:=ℕ)))
  have r : Primrec₂ (fun x : X × ℕ => (F x.1).name) :=
    Primrec₂.mk (h.name.comp ((fst.comp fst).pair snd))
  refine (rep_pr r n (nat_mod.comp snd n)).of_eq fun x => ?_
  change _ = rep (F x.1).name _ (Flat.bitsEquiv _ (fun i => Flat.bits x.2 i.val)).val
  rw [bits_val]

theorem columns : Primrec (fun x : X × ℕ × ℕ =>
    (F x.1).columnID x.2.1 x.2.2) := by
  have r : Primrec₂ (fun x : X × ℕ × ℕ => (F x.1).pairs) :=
    Primrec₂.mk (h.label.comp ((fst.comp fst).pair
      ((nat_div.comp snd (const 4)).pair (nat_mod.comp snd (const 4)))))
  exact rep_pr r (nat_mul.comp (const 4) (Flat.powTwo_pr.comp (h.tape.comp fst)))
    (nat_add.comp (nat_mul.comp (const 4) (fst.comp snd)) (snd.comp snd))

theorem arities : Primrec (fun x : X × ℕ => (F x.1).ar x.2) :=
  Primrec.ite (Primrec.eq.comp h.single (const true)) (const 1) (const 4)

theorem access : Flat.ClockAccess (fun x => (F x).game) where
  rows := (Flat.powTwo_pr.comp h.tape).to_comp
  vars := (nat_mul.comp (const 4) (Flat.powTwo_pr.comp h.tape)).to_comp
  tape := h.tape.to_comp
  draw := h.read.to_comp
  arity := ⟨_,h.arities.to_comp,fun _ _ => rfl⟩
  port := ⟨_,h.columns.to_comp,fun _ _ _ => rfl⟩
  rhs := ⟨_,h.rhs.to_comp,fun _ _ => rfl⟩

end Effective
end LinearTest.Canon
